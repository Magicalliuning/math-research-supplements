import FilterSparse
/- Restricting an assignment test to the free part lowers both the size
   of the price problem and the support required to certify an edge. -/
noncomputable section
namespace DelacorteFilter.Pin
open Finset
open scoped Classical
variable {P R : Type} [Fintype P]
variable (S : Finset P) (e : P ≃ R)

abbrev Moving (S : Finset P) := {i : P // i ∉ S}
def agrees (q : P ≃ R) := ∀ i ∈ S, q i = e i
def bill (g : Test P R) := ∑ i : {j // j ∈ S}, g.gain i.val (e i.val)
def reduced (g : Test P R) : Test (Moving S) (Moving S) :=
  ⟨fun i j => g.gain i.val (e j.val),g.target - bill S e g⟩

def extend (r : Equiv.Perm (Moving S)) : P ≃ R :=
  let h := Equiv.sumCompl (fun i => i ∈ S)
  h.symm.trans ((Equiv.sumCongr (Equiv.refl _) r).trans (h.trans e))

omit [Fintype P] in
theorem fixed (r : Equiv.Perm (Moving S)) : agrees S e (extend S e r) := by
  intro i hi
  let a := Equiv.sumCompl (fun i => i ∈ S)
  have u : a (.inl ⟨i,hi⟩) = i := rfl
  rw [← u]
  unfold extend
  rw [Equiv.trans_apply]
  change (Equiv.sumCongr (Equiv.refl _) r).trans (a.trans e)
      (a.symm (a (.inl ⟨i,hi⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype P] in
theorem moving (r : Equiv.Perm (Moving S)) (i : Moving S) :
    extend S e r i.val = e (r i).val := by
  let a := Equiv.sumCompl (fun i => i ∈ S)
  change extend S e r (a (.inr i)) = _
  unfold extend
  rw [Equiv.trans_apply]
  change (Equiv.sumCongr (Equiv.refl _) r).trans (a.trans e)
      (a.symm (a (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype P] in
theorem recover (q : P ≃ R) (pin : agrees S e q) :
    ∃ r : Equiv.Perm (Moving S), ∀ i : Moving S, q i.val = e (r i).val := by
  let b := q.trans e.symm
  have fixed' (i : P) (h : i ∈ S) : b i = i := by simp [b,pin i h]
  have stay (i : P) : i ∉ S ↔ b i ∉ S := by
    constructor
    · intro h hb
      exact h (b.injective (fixed' _ hb) ▸ hb)
    intro h hi
    exact h ((fixed' _ hi).symm ▸ hi)
  let r : Equiv.Perm (Moving S) :=
    Equiv.subtypeEquiv (p:=fun i => i ∉ S) (q:=fun i => i ∉ S) b stay
  exact ⟨r,fun i => (e.apply_symm_apply (q i.val)).symm⟩

theorem split (g : Test P R) (q : P ≃ R) (r : Equiv.Perm (Moving S))
    (pin : agrees S e q) (law : ∀ i : Moving S, q i.val = e (r i).val) :
    g.accepts q ↔ (reduced S e g).accepts r := by
  have sum := Equiv.sum_comp (Equiv.sumCompl (fun i => i ∈ S)) (fun i => g.gain i (q i))
  rw [Fintype.sum_sum_type] at sum
  change (∑ i : {a // a ∈ S}, g.gain i.val (q i.val)) +
    (∑ i : Moving S, g.gain i.val (q i.val)) = ∑ i, g.gain i (q i) at sum
  have h (i : {a // a ∈ S}) : q i.val = e i.val := pin i.val i.property
  simp only [h,law] at sum
  simp only [Test.accepts,reduced,bill]
  omega

theorem compressed (g : Test P R) (allowed : P → R → Prop)
    (valid : ∀ i ∈ S, allowed i (e i)) :
    (∃ q : P ≃ R, agrees S e q ∧ (∀ i, allowed i (q i)) ∧ g.accepts q) ↔
    (reduced S e g).sparse (fun i j => allowed i.val (e j.val)) := by
  rw [Test.violation _ _ (Equiv.refl _)]
  constructor
  · rintro ⟨q,pin,ok,a⟩
    obtain ⟨r,law⟩ := recover S e q pin
    refine ⟨r,fun i => ?_,(split S e g q r pin law).mp a⟩
    rw [← law]
    exact ok i.val
  rintro ⟨r,ok,a⟩
  have p := fixed S e r
  refine ⟨extend S e r,p,?_,(split S e g _ r p (moving S e r)).mpr a⟩
  intro i
  by_cases h : i ∈ S
  · rw [p i h];exact valid i h
  have l := moving S e r ⟨i,h⟩
  exact l.symm ▸ ok ⟨i,h⟩

end DelacorteFilter.Pin
#print axioms DelacorteFilter.Pin.recover
#print axioms DelacorteFilter.Pin.split
#print axioms DelacorteFilter.Pin.compressed
