import CheapDeletion

/-! A single exceptional event covers every sub-deletion. Away from that
event connectivity agrees exactly before and after each deletion. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open Finset SimpleGraph Cuts Retain Decompose FairStates Join
open scoped Classical
variable {n d k : ℕ} {G F : SimpleGraph (Fin n)} {I J : Finset (Fin n)} {ε : ℝ}

def changes (I : Finset (Fin n)) (F : SimpleGraph (Fin n)) :=
  ∃ J ⊆ I, ¬(F.Connected ↔ Joined F J)

lemma attach_back (hi : Stable F I) (hn : I.card<n)
    (hl : ∀ i∈I, ∃ y, F.Adj i y) (hj : J ⊆ I) (hc : Joined F J) : F.Connected := by
  have ho : ∃ x, x∉I := by
    by_contra! h
    have h0 : univ ⊆ I := fun x _ => h x
    have := card_le_card h0
    rw [card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨x,hx⟩ := ho
  have hu : x∉J := fun hh => hx (hj hh)
  have he : rest F J ≤ F := fun _ _ e => e.1
  rw [connected_iff_exists_forall_reachable]
  refine ⟨x,?_⟩
  intro v
  by_cases hm : v∈J
  · obtain ⟨w,hw⟩ := hl v (hj hm)
    have ht := Retain.avoid hi (hj hm) hw
    exact ((hc x hu w (fun h => ht (hj h))).mono he).trans hw.symm.reachable
  exact (hc x hu v hm).mono he

lemma cause (hg : F ≤ G) (hi : Stable G I) (hn : I.card<n) (he : changes I F) :
    risk I F ∨ ∃ i∈I, ¬Live G i F := by
  have hs : Stable F I := fun _ h _ h' e => hi _ h _ h' (hg e)
  obtain ⟨J,hj,hne⟩ := he
  by_cases hc : F.Connected
  · exact Or.inl ⟨hc,fun h => hne (iff_of_true hc (joined_down hc hs h hj))⟩
  right
  by_contra! hl
  refine hne (iff_of_false hc (fun h => hc (attach_back hs hn ?_ hj h)))
  intro i h
  obtain ⟨w,_,e⟩ := hl i h
  exact ⟨w,e⟩

theorem cost_changes (hi : Good G d k I) (hn : k<n) :
    pr G (changes I) ≤ pr G (risk I) + k*(1/2:ℝ)^d := by
  let dead := fun i (F : SimpleGraph (Fin n)) => ¬ Live G i F
  have ht : pr G (changes I) ≤ pr G (fun F => risk I F ∨ ∃ i ∈ I, dead i F) :=
    pr_mono fun _ hf hh => cause hf hi.1 (by rw [hi.2.1];exact hn) hh
  apply (ht.trans (FairStates.union _ _ _)).trans
  apply add_le_add le_rfl
  apply (union_bound G I dead).trans
  have h1 (i) (hh : i∈I) : pr G (dead i) ≤ (1/2:ℝ)^d := by
    unfold dead
    rw [compl,prob_live,sub_sub_cancel]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hi.2.2 i hh).le
  have h2 := sum_le_sum (s:=I) h1
  simpa only [sum_const,nsmul_eq_mul,hi.2.1] using h2

lemma enough_degree (hk : 0<k) (d : ℕ) (he : 0<ε) :
    ∃ D : ℕ, d ≤ D ∧ k*(1/2:ℝ)^D < ε := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (div_pos he hp) (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨d+j,by omega,?_⟩
  rw [mul_comm,← lt_div_iff₀ hp]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hj

theorem robust (h : {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite)
    (hk : 0<k) (d : ℕ) (hε : 0<ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)), k<n ∧
      IsHalfConnected G ∧ Good G d k I ∧ pr G (changes I) < ε := by
  obtain ⟨D,hd,he⟩ := enough_degree hk d (half_pos hε)
  obtain ⟨n,G,I,hn,hg,hi,hq⟩ := cheap h hk D (half_pos hε)
  have ht := cost_changes hi hn
  exact ⟨n,G,I,hn,hg,⟨hi.1,hi.2.1,fun x hx => hd.trans_lt (hi.2.2 _ hx)⟩,
    by linarith only [ht,he,hq]⟩

theorem robust_iff :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite ↔
    ∀ k d : ℕ, 0 < k → ∀ ε : ℝ, 0<ε →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)), k<n ∧
      IsHalfConnected G ∧ Good G d k I ∧ pr G (changes I) < ε := by
  refine ⟨fun h _ _ hk _ he => robust h hk _ he,?_⟩
  intro h hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨n,G,_,hn,hg,_⟩ := h (b+1) 0 (by omega) 1 (by norm_num)
  have := hb (show n ∈ {m | ∃ F : SimpleGraph (Fin m), IsHalfConnected F} from ⟨G,hg⟩)
  omega

theorem compare_prob (G : SimpleGraph (Fin n)) {P Q R : SimpleGraph (Fin n) → Prop}
    (h : ∀ F, ¬R F → (P F ↔ Q F)) :
    |pr G P - pr G Q| ≤ pr G R := by
  have h1 : pr G P ≤ pr G (fun F => Q F ∨ R F) := by
    apply pr_mono
    intro F _ hp
    by_cases he : R F
    · exact .inr he
    exact .inl ((h F he).mp hp)
  have h2 : pr G Q ≤ pr G (fun F => P F ∨ R F) := by
    apply pr_mono
    intro F _ hq
    by_cases he : R F
    · exact .inr he
    exact .inl ((h F he).mpr hq)
  rw [abs_le]
  constructor <;> linarith only [h1,h2,FairStates.union G Q R,FairStates.union G P R]

theorem all_subsets (hg : IsHalfConnected G) (hj : J ⊆ I) :
    |pr G (fun F => Joined F J) - 1/2| ≤ pr G (changes I) := by
  rw [← (half G).mp hg]
  exact compare_prob G (fun F hh => Iff.symm (by
    by_contra hn;exact hh ⟨J,hj,hn⟩))

#check robust_iff
#print axioms cost_changes
#print axioms robust
#print axioms robust_iff
#print axioms all_subsets
end OMA.S_half_connected_spanning_subgraphs.Dom
