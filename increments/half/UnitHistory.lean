import Mathlib.Data.List.Induction
import Backlinks

namespace OMA.S_half_connected_spanning_subgraphs.Join.Rails.Network
open SimpleGraph Triple
open scoped Classical

def Alive (N : Network) := 0 < N.L ∧ 0 < N.R

theorem next_alive (N : Network) (hd : N.Distinct) (h : N.Alive) (c : Choice) :
    (N.choose c).Alive := by
  have hc := clear_after N hd.1 hd.2
  have h1 := attach_left N.next hc.1 hc.2.2.1
  have h2 := attach_right N.next hc.2.1 hc.2.2.2
  have h3 := double_link N hd
  have h4 := recurrence N
  unfold Alive at *
  cases c <;> simp only [choose] <;> omega

theorem unit_step (N : Network) (hd : N.Distinct) (h : N.Alive) (c : Choice) :
    ((N.choose c).D = 1 ∨ (N.choose c).D = -1) ↔
    (N.D = 1 ∨ N.D = -1) ∧ c = Choice.plain := by
  have hh := N.bounds
  rw [choose_delta N hd c,N.diff]
  unfold Alive at h
  cases c with
  | plain => exact ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩
  | left =>
    refine iff_of_false ?_ (fun h => by cases h.2)
    change ¬(((N.L:ℤ)-N.R-N.U-N.R)=1 ∨ ((N.L:ℤ)-N.R-N.U-N.R) = -1)
    omega
  | right =>
    refine iff_of_false ?_ (fun h => by cases h.2)
    change ¬(((N.L:ℤ)-N.R+N.U+N.L)=1 ∨ ((N.L:ℤ)-N.R+N.U+N.L) = -1)
    omega
  | both =>
    refine iff_of_false ?_ (fun h => by cases h.2)
    change ¬(2*((N.L:ℤ)-N.R)=1 ∨ 2*((N.L:ℤ)-N.R) = -1)
    omega

def history (N : Network) : List Choice → Network
  | [] => N
  | c::cs => (N.choose c).history cs

theorem unit_history (N : Network) (hd : N.Distinct) (h : N.Alive) (cs : List Choice) :
    ((N.history cs).D = 1 ∨ (N.history cs).D = -1) ↔
    (N.D = 1 ∨ N.D = -1) ∧ ∀ c ∈ cs, c = Choice.plain := by
  induction cs generalizing N with
  | nil => simp [history]
  | cons c cs ih =>
    rw [history,ih (N.choose c) (N.distinct c) (next_alive N hd h c),unit_step N hd h c]
    simp only [List.forall_mem_cons,and_assoc]

#print axioms unit_history
end OMA.S_half_connected_spanning_subgraphs.Join.Rails.Network

namespace OMA.S_half_connected_spanning_subgraphs.Join.Rails.Network

def scale : Choice → ℕ
  | .plain => 8
  | .left => 16
  | .right => 16
  | .both => 32

theorem step_bounds (N : Network) (hd : N.Distinct) (c : Choice) :
    let M := N.choose c
    M.T = scale c*N.T ∧ 4*M.U = scale c*(N.U+N.L+N.R+N.C) ∧
    8*M.L ≤ 7*(scale c*N.U) ∧ 8*M.R ≤ 7*(scale c*N.U) := by
  have hc := clear_after N hd.1 hd.2
  have h1 := attach_left N.next hc.1 hc.2.2.1
  have h2 := attach_right N.next hc.2.1 hc.2.2.2
  have h3 := double_link N hd
  have h4 := recurrence N
  have hh := N.bounds
  cases c <;> simp only [choose,scale] <;> omega

lemma scale_pos (c : Choice) : 0 < scale c := by cases c <;> decide

lemma step_U (N : Network) (hd : N.Distinct) (c : Choice) :
    (N.choose c).U ≤ scale c*N.U := by
  have h := (step_bounds N hd c).2.1
  have hh := N.bounds
  have := Nat.mul_le_mul_left (scale c) (show N.U+N.L+N.R+N.C ≤ 4*N.U by omega)
  rw [mul_left_comm (scale c) 4] at this
  omega

lemma two_U (N : Network) (hd : N.Distinct) (c d : Choice) :
    32*((N.choose c).choose d).U ≤ 29*(scale d*(scale c*N.U)) := by
  let M := N.choose c
  have h := step_bounds N hd c
  have h1 := N.step_U hd c
  have h2 := (step_bounds M (N.distinct c) d).2.1
  have h3 := M.bounds
  have ha : 8*(M.U+M.L+M.R+M.C) ≤ 29*(scale c*N.U) := by
    unfold M at *;omega
  have he := Nat.mul_le_mul_left (scale d) ha
  rw [mul_left_comm (scale d) 8, ← h2,mul_left_comm (scale d) 29,← mul_assoc 8 4] at he
  exact he

lemma history_bound (N : Network) (hd : N.Distinct) (cs : List Choice) (r : ℕ)
    (hr : 2*r ≤ cs.length) :
    32^r * (N.history cs).U * N.T ≤ 29^r * N.U * (N.history cs).T := by
  induction cs using List.twoStepInduction generalizing N r with
  | nil =>
    simp only [List.length_nil] at hr
    rw [show r=0 by omega]
    simp [history]
  | singleton c =>
    have hs := N.step_U hd c
    have h : r=0 := by simp only [List.length_cons,List.length_nil] at hr;omega
    rw [h,history,history,(step_bounds N hd c).1,pow_zero,pow_zero,one_mul,one_mul,
      mul_left_comm N.U]
    simpa only [mul_assoc] using Nat.mul_le_mul_right N.T hs
  | cons_cons c d cs ih _ =>
    let M := (N.choose c).choose d
    have hm : M.T = scale d*(scale c*N.T) := by
      unfold M;rw [(step_bounds _ (N.distinct c) d).1,(step_bounds N hd c).1]
    have hm' : M.Distinct := distinct _ _
    have ht := two_U N hd c d
    have hk : M.U ≤ scale d*(scale c*N.U) := by unfold M;omega
    simp only [List.length_cons] at hr
    rw [history,history]
    cases r with
    | zero =>
      have hi := ih M hm' 0 (by omega)
      rw [hm] at hi
      apply le_of_mul_le_mul_left _ (Nat.mul_pos (scale_pos d) (scale_pos c))
      calc
        _ = 32^0 * (M.history cs).U * (scale d*(scale c*N.T)) := by unfold M;ring
        _ ≤ _ := hi
        _ ≤ 29^0 * (scale d*(scale c*N.U)) * (M.history cs).T :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
        _ = _ := by unfold M;ring
    | succ r =>
      have hi := ih M hm' r (by omega)
      rw [hm] at hi
      apply le_of_mul_le_mul_left _ (Nat.mul_pos (scale_pos d) (scale_pos c))
      calc
        _ = 32*(32^r * (M.history cs).U * (scale d*(scale c*N.T))) := by unfold M;ring
        _ ≤ _ := Nat.mul_le_mul_left 32 hi
        _ = (32*M.U)*(29^r * (M.history cs).T) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ht
        _ = _ := by unfold M;ring

#print axioms history_bound
end OMA.S_half_connected_spanning_subgraphs.Join.Rails.Network

namespace OMA.S_half_connected_spanning_subgraphs.Join.Rails.Network
open SimpleGraph Triple
open scoped Classical

theorem sixteen (N : Network) (hd : N.Distinct) (cs : List Choice) (hr : 16 ≤ cs.length) :
    2 * (N.history cs).U < (N.history cs).T := by
  have hp := history_bound N hd cs 8 hr
  have hb := (bounds N).2.2.2.2
  have h := hp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb))
  have ht : 0 < N.T := Nat.two_pow_pos _
  rw [mul_right_comm (29^8) N.T] at h
  have he := le_of_mul_le_mul_right h ht
  have hpos : 0 < (N.history cs).T := Nat.two_pow_pos _
  norm_num at he
  omega

theorem no_history_partner {l n : ℕ} {K : SimpleGraph (Fin l)} {c d y : Fin l}
    (N : Network) (hN : N.Distinct) (cs : List Choice) (hr : 16 ≤ cs.length)
    (f : Fin (N.history cs).size ↪ Fin n) (g : Fin l ↪ Fin n)
    (h : Frame3 f g (N.history cs).a (N.history cs).b (N.history cs).x c d y)
    (hd : Disjoint ((N.history cs).graph.map f) (K.map g)) :
    2 * connectingCount ((N.history cs).graph.map f ⊔ K.map g) <
      2 ^ ((N.history cs).graph.map f ⊔ K.map g).edgeSet.ncard := by
  let M := N.history cs
  have he : connectingCount (M.graph.map f ⊔ K.map g) ≤ M.U * 2^K.edgeSet.ncard := by
    unfold connectingCount U Z ways
    rw [count_pairs hd (fun G => G.Connected), ← all_count K, ← Set.ncard_prod]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro ⟨A,B⟩ ⟨hA,hB,hh⟩
    have hu := ((triple_connected h).mp hh).1
    refine ⟨⟨hA,?_⟩,hB⟩
    intro i
    rcases hu i with hp|hp|hp
    · exact ⟨M.a,.inl rfl,hp⟩
    · exact ⟨M.b,.inr (.inl rfl),hp⟩
    · exact ⟨M.x,.inr (.inr rfl),hp⟩
  rw [joined_total hd]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 he)
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (sixteen N hN cs hr) (Nat.two_pow_pos _)

#print axioms sixteen
#print axioms no_history_partner
end OMA.S_half_connected_spanning_subgraphs.Join.Rails.Network
