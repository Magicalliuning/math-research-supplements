import StarEnergy
namespace ForestStar
open SimpleGraph ForestRoots ForestPivot

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma largePair (L : Finset (V × V)) (T : V → V → ℤ)
    (diag : ∀ e ∈ L, T e.2 e.2 < 0) (pos : 0 < energy L T) :
    ∃ e ∈ L, ∃ k ∈ L, e ≠ k ∧ 0 < T e.2 k.2 ∧
      -(T e.2 e.2 + T k.2 k.2) < (L.card - 1 : ℤ) * T e.2 k.2 := by
  let n : ℤ := L.card
  let t := fun e k : V × V => (n-1)*T e.2 k.2 + (T e.2 e.2 + T k.2 k.2)
  let D := ∑ e ∈ L, T e.2 e.2
  let S := ∑ e ∈ L, ∑ k ∈ L, T e.2 k.2
  have hpos : 0 < D + S := by
    unfold energy at pos
    rwa [Finset.sum_add_distrib] at pos
  have hn : 1 < n := by
    by_contra! h
    have k : L.card ≤ 1 := by unfold n at h; exact_mod_cast h
    apply (not_le_of_gt pos)
    unfold energy
    apply Finset.sum_nonpos
    intro e he
    have sub : L = {e} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨he,fun x hx => Finset.card_le_one.mp k x hx e he⟩
    rw [sub,Finset.sum_singleton]
    linarith only [diag e he]
  have row (e : V × V) : ∑ k ∈ L, t e k =
      (n-1) * ∑ k ∈ L, T e.2 k.2 + (n*T e.2 e.2 + D) := by
    unfold t D n
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_const,nsmul_eq_mul]
  have total : (∑ e ∈ L, ∑ k ∈ L, t e k) =
      (n-1)*S + (n*D+n*D) := by
    simp_rw [row]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have di : (∑ e ∈ L, t e e) = (n+1)*D := by
    unfold D
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    unfold t
    ring
  by_contra! deny
  have bad : (∑ e ∈ L, ∑ k ∈ L, t e k) ≤ ∑ e ∈ L, t e e := by
    apply Finset.sum_le_sum
    intro e he
    rw [← Finset.add_sum_erase L (fun k => t e k) he]
    apply add_le_of_nonpos_right
    apply Finset.sum_nonpos
    intro k hk
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hk
    unfold t
    rcases lt_or_ge 0 (T e.2 k.2) with gt|le
    · have h : (n-1)*T e.2 k.2 ≤ -(T e.2 e.2 + T k.2 k.2) := deny e he k mem ne.symm gt
      linarith only [h]
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) le)
        (add_nonpos (diag _ he).le (diag _ mem).le)
  rw [total,di] at bad
  linarith only [bad,mul_pos (sub_pos.mpr hn) hpos]

variable {P B : Edges V} {a b c d x y : V}

lemma linkCongr (h : (fromEdgeSet P).Reachable x y) (B : Edges V) (a b : V) :
    link P B a b x y = link P B a b x x := by
  rw [selfLink]
  have eq : {F ∈ free P B (insert a {b}) x | (fromEdgeSet F).Reachable y x} =
      free P B (insert a {b}) x := by
    ext F
    exact ⟨fun h => h.1,fun k => ⟨k,h.symm.mono (fromEdgeSet_mono k.1.1)⟩⟩
  unfold link
  rw [eq]
  rfl

lemma diagGain (hd : Disjoint P B) (hab : a ≠ b) (hcd : c ≠ d)
    (he : s(a,b) ∉ P ∪ B) (hf : s(c,d) ∉ P ∪ B) (hne : s(a,b) ≠ s(c,d))
    (hac : ¬(fromEdgeSet P).Reachable a c) (had : ¬(fromEdgeSet P).Reachable a d)
    {e : V × V} (hg : e ∈ ports P B a) :
    let g := s(e.1,e.2)
    let C := B \ {g}
    gain P B a b c d e.2 e.2 =
      Z (insert s(a,b) P) B * Z (insert s(a,b) (insert s(c,d) (insert g P))) C -
      Z (insert s(a,b) (insert s(c,d) P)) B * Z (insert s(a,b) (insert g P)) C := by
  have hd' := Set.disjoint_insert_left.mpr ⟨(show s(c,d) ∉ B from fun k => hf (Or.inr k)),hd⟩
  have he' : s(a,b) ∉ insert s(c,d) P ∪ B := by rw [Set.insert_union]; simp [hne,he]
  have hg' := hg
  rw [← samePorts hac had hcd] at hg'
  unfold gain
  rw [selfLink,selfLink,exitZ hd hab he hg,exitZ hd' hab he' hg',
    Set.insert_comm s(e.1,e.2) s(c,d)]

end ForestStar
