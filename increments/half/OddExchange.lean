import Parity
import Cancellation

/-! Parity rigidity for arbitrary contact exchanges. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph Parity
open scoped Classical
variable {n : ℕ} {a b : Fin n} {H : SimpleGraph (Fin n)} {X Z : Set (Fin n)}

lemma move_xor (_hx : Clean a b X) (hz : Clean a b Z) (H : SimpleGraph (Fin n)) :
    move a b X (move a b Z H) = move a b (xorSet X Z) H := by
  have he (i j : Fin n) :
      perm a b Z (perm a b X i j) (perm a b X j i) = perm a b (xorSet X Z) i j := by
    have hp := stable hz X j i
    unfold perm at hp ⊢
    by_cases h : j ∈ X <;> by_cases k : j ∈ Z <;>
      simp [h,k,xorSet] at hp ⊢ <;> simp_all
  ext i j
  change H.Adj (perm a b Z (perm a b X i j) (perm a b X j i))
    (perm a b Z (perm a b X j i) (perm a b X i j)) ↔
    H.Adj (perm a b (xorSet X Z) i j) (perm a b (xorSet X Z) j i)
  rw [he,he]

lemma connected_of_positive (h : 0 < connectingCount H) : H.Connected := by
  unfold connectingCount at h
  obtain ⟨G,hG,hg⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
  exact hg.mono hG

lemma odd_of_wired_odd (hab : a ≠ b) (hc : H.Connected)
    (hy : (wired H a b).ncard % 2 = 1) : connectingCount H % 2 = 1 := by
  obtain ⟨_,c,hc',_,ho⟩ := (wired_odd hab H).mp hy
  exact (connected_odd H a).mpr ⟨hc,c,hc',ho⟩

lemma odd_opposite (hab : a ≠ b) (ho : connectingCount H % 2 = 1)
    (hy : (wired H a b).ncard % 2 ≠ 1) :
    ∃ c, c a = false ∧ c b = true ∧ Opp H c := by
  have hh := ((connected_odd H a).mp ho).1
  apply (split_odd_of_connected hab hh).mp
  have hb := split_plus_connected H a b
  omega

private lemma no_pair {c d : Fin n → Bool} (hx : Clean a b X)
    (hc : Opp H c) (hd : Opp (move a b X H) d)
    (ht : d a ≠ d b) : ¬ PairWitness a b H X := by
  rintro ⟨i,j,hi,hj,hr,hbad⟩
  have hh : Opp (inside a b H) c := fun _ _ h => hc _ _ h.1
  have hk : Opp (inside a b H) d := by
    rw [← inside_move a b X H]
    exact fun _ _ h => hd _ _ h.1
  have he := opp_reach hh hk hr
  have edge {v} (h : PrivateAt a b H v) :
      (d v = d a ↔ v ∈ X) := by
    by_cases hm : v ∈ X
    · have k := hd b v ((moved_b hx hm).mpr h.2.1)
      have : d v = d a := by
        cases e1 : d v <;> cases e2 : d a <;> cases e3 : d b <;> simp_all
      exact iff_of_true this hm
    · exact iff_of_false (hd a v ((same_a hx hm).mpr h.2.1)).symm hm
  have same {p q r : Bool} (hp : r ≠ p) (hq : r ≠ q) : p=q := by
    cases r <;> cases p <;> cases q <;> simp_all
  have hc' := same (hc a i hi.2.1) (hc a j hj.2.1)
  have hd' : d i = d j := by
    rw [hc'] at he
    by_cases h : c j = d i
    · exact h.symm.trans (he.mp h)
    · exact same h (mt he.mpr h)
  exact hbad ((edge hi).symm.trans (by rw [hd'];exact edge hj))

theorem odd_rigidity (hab : a ≠ b) (hx : Clean a b X)
    (hy : (wired H a b).ncard % 2 ≠ 1)
    (h1 : connectingCount H % 2 = 1)
    (h2 : connectingCount (move a b X H) % 2 = 1) :
    connectingCount (move a b X H) = connectingCount H := by
  obtain ⟨c,hca,hcb,hc⟩ := odd_opposite hab h1 hy
  have hy' : (wired (move a b X H) a b).ncard % 2 ≠ 1 := by
    rw [(same_totals hx H).2];exact hy
  obtain ⟨d,hda,hdb,hd⟩ := odd_opposite hab h2 hy'
  have hs : c a ≠ c b := by rw [hca,hcb];decide
  have ht : d a ≠ d b := by rw [hda,hdb];decide
  have swapped (G : SimpleGraph (Fin n)) : move b a X G = move a b X G := by
    ext i j; unfold move; simp only [perm,Equiv.swap_comm b a]
  have hx' : Clean b a X := ⟨hx.2,hx.1⟩
  have zero (G : SimpleGraph (Fin n)) {p q : Fin n → Bool}
      (hp : Opp G p) (hq : Opp (move a b X G) q) (ht' : q a ≠ q b) :
      (cuts a b G X).ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    apply Set.eq_empty_of_forall_notMem
    intro A h
    rcases witness_of_cut ⟨A,h⟩ with hw|hw
    · exact no_pair hx hp hq ht' hw
    · exact no_pair hx' hp (by rw [swapped];exact hq) ht'.symm hw
  have hq := zero H hc hd ht
  have hp := zero (move a b X H) hd (q:=c) (by rw [invol hx];exact hc) hs
  have he := exchange_identity hab hx H
  omega

#print axioms move_xor
#print axioms odd_rigidity
end OMA.S_half_connected_spanning_subgraphs.Join.Switch

namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph Parity
open scoped Classical
variable {n : ℕ} {a b : Fin n} {H : SimpleGraph (Fin n)} {X Z : Set (Fin n)}

def Spectrum (a b : Fin n) (H : SimpleGraph (Fin n)) : Set ℕ :=
  {m | ∃ X, Clean a b X ∧ connectingCount (move a b X H) = m}

lemma switch_between (hx : Clean a b X) (hz : Clean a b Z) (H : SimpleGraph (Fin n)) :
    move a b (xorSet Z X) (move a b X H) = move a b Z H := by
  rw [move_xor (xor_clean hz hx) hx]
  have he : xorSet (xorSet Z X) X = Z := by
    ext v
    simp only [xorSet,Set.mem_ofPred_eq]
    tauto
  rw [he]

theorem single_odd (hab : a ≠ b) (hy : (wired H a b).ncard % 2 ≠ 1)
    {p q : ℕ} (hp : p ∈ Spectrum a b H) (hq : q ∈ Spectrum a b H)
    (op : p%2 = 1) (oq : q%2 = 1) : p = q := by
  obtain ⟨X,hx,rfl⟩ := hp
  obtain ⟨Z,hz,rfl⟩ := hq
  have h : (wired (move a b X H) a b).ncard % 2 ≠ 1 := by
    rw [(same_totals hx H).2];exact hy
  have he := odd_rigidity hab (xor_clean hz hx) h op (by
    rw [switch_between hx hz]; exact oq)
  rw [switch_between hx hz] at he
  exact he.symm

theorem spectrum_dichotomy (hab : a ≠ b) (H : SimpleGraph (Fin n)) :
    (∀ p ∈ Spectrum a b H, 0 < p → p%2 = 1) ∨
    (∀ p ∈ Spectrum a b H, ∀ q ∈ Spectrum a b H, p%2 = 1 → q%2 = 1 → p=q) := by
  by_cases hy : (wired H a b).ncard % 2 = 1
  · left
    rintro p ⟨X,hx,rfl⟩ hp
    apply odd_of_wired_odd hab (connected_of_positive hp)
    rw [(same_totals hx H).2];exact hy
  exact Or.inr (fun _ hp _ hq => single_odd hab hy hp hq)

theorem no_four (hab : a ≠ b) (H : SimpleGraph (Fin n)) (k : ℕ) :
    ¬ (k ∈ Spectrum a b H ∧ k+1 ∈ Spectrum a b H ∧
      k+2 ∈ Spectrum a b H ∧ k+3 ∈ Spectrum a b H) := by
  rintro ⟨h0,h1,h2,h3⟩
  rcases spectrum_dichotomy hab H with ho|hu
  · have := ho _ h1 (by omega)
    have := ho _ h2 (by omega)
    omega
  · by_cases hk : k%2=1
    · have := hu _ h0 _ h2 hk (by omega)
      omega
    · have := hu _ h1 _ h3 (by omega) (by omega)
      omega

theorem half_wired_even (hab : a ≠ b) (h : IsHalfConnected H)
    (hm : 2 ≤ H.edgeSet.ncard) : (wired H a b).ncard % 2 ≠ 1 := by
  intro hw
  unfold IsHalfConnected at h
  have hc := connected_of_positive (H:=H) (by have := Nat.two_pow_pos H.edgeSet.ncard;omega)
  have ho := odd_of_wired_odd hab hc hw
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hm
  rw [hu,pow_add] at h
  omega

theorem half_not_both (hab : a ≠ b) (h : IsHalfConnected H) (hm : 2 ≤ H.edgeSet.ncard) :
    ¬(connectingCount H-1 ∈ Spectrum a b H ∧ connectingCount H+1 ∈ Spectrum a b H) := by
  rintro ⟨hp,hq⟩
  have hw := half_wired_even hab h hm
  unfold IsHalfConnected at h
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hm
  rw [hu,pow_add] at h
  have hu' := Nat.two_pow_pos u
  have := single_odd hab hw hp hq (by omega) (by omega)
  omega

theorem odd_excludes_common (hab : a ≠ b) (hy : (wired H a b).ncard % 2 ≠ 1)
    {p : ℕ} (hp : p ∈ Spectrum a b H) (op : p%2=1) :
    ∀ v, ¬(H.Adj a v ∧ H.Adj b v) := by
  obtain ⟨X,hx,rfl⟩ := hp
  obtain ⟨c,ha,hb,hc⟩ := odd_opposite hab op (by rw [(same_totals hx H).2]; exact hy)
  rintro v ⟨hv,hv'⟩
  have he : (move a b X H).Adj a v ∧ (move a b X H).Adj b v := by
    by_cases hm : v ∈ X
    · exact ⟨(moved_a hx hm).mpr hv',(moved_b hx hm).mpr hv⟩
    exact ⟨(same_a hx hm).mpr hv,(same_b hx hm).mpr hv'⟩
  have h1 := hc _ _ he.1
  have h2 := hc _ _ he.2
  cases hh : c v <;> simp_all

#print axioms single_odd
#print axioms spectrum_dichotomy
#print axioms no_four
#print axioms half_not_both
#print axioms odd_excludes_common
end OMA.S_half_connected_spanning_subgraphs.Join.Switch
