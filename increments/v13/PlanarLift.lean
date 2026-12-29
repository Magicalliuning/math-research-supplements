import PlaneRows

noncomputable section
namespace V13.Orbit
variable {ι : Type} {s : Finset ι} {v : ι → E} {p : ι → ι} {q : ι → ℝ}

def Q (v : ι → E) (p : ι → ι) (s : Finset ι) (q : ι → ℝ) (u : E) :=
  ∑ i ∈ s, q i * loss v p u i

def B (v : ι → E) (p : ι → ι) (s : Finset ι) (q : ι → ℝ) (u z : E) :=
  ∑ i ∈ s, q i * (inner ℝ u (spoke v i) * inner ℝ z (v i-v (p i)) +
    inner ℝ z (spoke v i) * inner ℝ u (v i-v (p i)))

theorem quadratic (v : ι → E) (p : ι → ι) (s : Finset ι) (q : ι → ℝ) (u z : E) (t : ℝ) :
    Q v p s q (u+t • z) = Q v p s q u + t*B v p s q u z + t^2*Q v p s q z := by
  unfold Q B
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [loss,inner_add_left,real_inner_smul_left]
  ring

theorem zeroMixed (non : ∀ u, 0 ≤ Q v p s q u) {z : E} (e : Q v p s q z = 0) (u : E) :
    B v p s q u z = 0 := by
  by_contra bad
  let t := -(Q v p s q u+1) / B v p s q u z
  have h := non (u+t • z)
  rw [quadratic,e,mul_zero,show t*B v p s q u z = _ from
    div_mul_cancel₀ (-(Q v p s q u+1)) bad] at h
  linarith

theorem traceQ (v : ι → E) (p : ι → ι) (s : Finset ι) (q : ι → ℝ) :
    (∑ i ∈ s, q i * inner ℝ (spoke v i) (v i-v (p i))) =
    ∑ k, Q v p s q (axis k) := by
  have e (u z : E) : inner ℝ u z = ∑ k, inner ℝ (axis k) u * inner ℝ (axis k) z := by
    change _ = ∑ k : Fin 3, inner ℝ (EuclideanSpace.single k 1) u *
      inner ℝ (EuclideanSpace.single k 1) z
    simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm];rfl
  unfold Q
  rw [Finset.sum_comm (s:=Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e,Finset.mul_sum];rfl

theorem threeSplit (v : ι → E) (p : ι → ι) (s : Finset ι) (q : ι → ℝ)
    (a b c : E) (x y z : ℝ) :
    Q v p s q (x • a + y • b + z • c) =
      x^2 * Q v p s q a + y^2 * Q v p s q b + z^2 * Q v p s q c +
      x*y*B v p s q a b + x*z*B v p s q a c + y*z*B v p s q b c := by
  unfold Q B
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [loss,inner_add_left,real_inner_smul_left]
  ring

theorem swapB (v : ι → E) (p : ι → ι) (s : Finset ι) (q : ι → ℝ) (x y : E) :
    B v p s q x y = B v p s q y x := by
  unfold B
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_comm]

end V13.Orbit

noncomputable section
namespace V13.Orbit

variable {ι : Type} {s : Finset ι} {v : ι → E} {p : ι → ι} {q : ι → ℝ} {r : ι}
    {a b c : E}

def generates (a b c : E) := ∀ u : E, ∃ x y z : ℝ, u = x • a + y • b + z • c

theorem standardBasis : generates (axis 0) (axis 1) (axis 2) := by
  intro u
  refine ⟨u 0,u 1,u 2,?_⟩
  ext i
  fin_cases i <;> simp [axis,Fin.ext_iff]

theorem pure (v : ι → E) (p : ι → ι) (s : Finset ι) (q : ι → ℝ)
    (ua : Q v p s q a = 0) (ub : Q v p s q b = 0)
    (ab : B v p s q a b = 0) (ac : B v p s q a c = 0) (bc : B v p s q b c = 0)
    (x y z : ℝ) :
    Q v p s q (x • a + y • b + z • c) = z^2 * Q v p s q c := by
  rw [threeSplit,ua,ub,ab,ac,bc]
  ring

theorem mixedOfNull (nn : ∀ u, 0 ≤ Q v p s q u)
    (ua : Q v p s q a = 0) (ub : Q v p s q b = 0) (c : E) :
    B v p s q a b = 0 ∧ B v p s q a c = 0 ∧ B v p s q b c = 0 :=
  ⟨zeroMixed nn ub a,(swapB _ _ _ _ _ _).trans (zeroMixed nn ua c),
    (swapB _ _ _ _ _ _).trans (zeroMixed nn ub c)⟩

theorem tracePos (nn : ∀ u, 0 ≤ Q v p s q u) (pc : 0 < Q v p s q c) :
    0 < ∑ i ∈ s, q i * inner ℝ (spoke v i) (v i-v (p i)) := by
  rw [traceQ]
  by_contra! h
  have eq := (Finset.sum_eq_zero_iff_of_nonneg
    (s:=Finset.univ) (fun i _ => nn (axis i))).mp
    (le_antisymm h (Finset.sum_nonneg fun _ _ => nn _))
  have zero (i) := eq i (Finset.mem_univ i)
  obtain ⟨ab,ac,bc⟩ := mixedOfNull nn (zero 0) (zero 1) (axis 2)
  obtain ⟨x,y,z,e⟩ := standardBasis c
  rw [e,pure _ _ _ _ (zero 0) (zero 1) ab ac bc,zero,mul_zero] at pc
  exact lt_irrefl _ pc

theorem projectedSum (active : ∀ i ∈ s, testRow v p i (shadow a b) = 0) (q : ι → ℝ) :
    Q v p s q a + Q v p s q b = 0 := by
  unfold Q
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← mul_add]
  have z := active i hi
  rw [testRow,shadowEval] at z
  exact mul_eq_zero_of_right _ z

/-- Four linear equalities in nonnegative weights on projected tight
steps, and one strictly positive height evaluation. -/
def vertical (v : ι → E) (r : ι) (p : ι → ι) (a b c : E) :=
  ∃ (s : Finset ι) (q : ι → ℝ), s.card ≤ 5 ∧
    (∀ i ∈ s, i ≠ r ∧ testRow v p i (shadow a b) = 0 ∧ 0 ≤ q i) ∧
    Q v p s q a = 0 ∧ B v p s q a b = 0 ∧ B v p s q a c = 0 ∧
      B v p s q b c = 0 ∧ 0 < Q v p s q c

theorem activeVertical (span : generates a b c) :
    activeReject v r p (shadow a b) ↔ vertical v r p a b c := by
  constructor
  · rintro ⟨s,q,card,good,tr,nn⟩
    change ∀ u, 0 ≤ Q v p s q u at nn
    have e := projectedSum (v:=v) (p:=p) (s:=s) (a:=a) (b:=b)
      (fun i hi => (good i hi).2.1) q
    have ua : Q v p s q a = 0 := by linarith only [e,nn a,nn b]
    have ub : Q v p s q b = 0 := by linarith only [e,ua]
    obtain ⟨ab,ac,bc⟩ := mixedOfNull nn ua ub c
    refine ⟨s,q,card,good,ua,ab,ac,bc,?_⟩
    by_contra! bad
    have z := le_antisymm bad (nn c)
    rw [traceQ] at tr
    apply tr.not_ge
    apply Finset.sum_nonpos
    intro i _
    obtain ⟨x,y,t,eq⟩ := span (axis i)
    rw [eq,pure _ _ _ _ ua ub ab ac bc,z,mul_zero]
  rintro ⟨s,q,card,good,ua,ab,ac,bc,pos⟩
  have ub : Q v p s q b = 0 := by
    have e := projectedSum (v:=v) (p:=p) (s:=s) (a:=a) (b:=b)
      (fun i hi => (good i hi).2.1) q
    linarith only [ua,e]
  have nn (u) : 0 ≤ Q v p s q u := by
    obtain ⟨x,y,z,e⟩ := span u
    rw [e,pure _ _ _ _ ua ub ab ac bc]
    exact mul_nonneg (sq_nonneg _) pos.le
  exact ⟨s,q,card,good,tracePos nn pos,nn⟩

theorem vertical_iff (span : generates a b c) (nz : a ≠ 0)
    (ok : flatSteps v r p a b) :
    excludes v r p ↔ vertical v r p a b c :=
  (planeAlternative nz ok).trans (activeVertical span)

theorem liftFour [Fintype ι] (box' : box v r) (tree : rooted r p)
    (span : generates a b c) (nz : a ≠ 0) (ok : flatSteps v r p a b)
    (no : ¬vertical v r p a b c) : ∃ m ≤ Fintype.card ι, attainable m :=
  recover box' tree (fun m => no ((vertical_iff span nz ok).mp m))

end V13.Orbit

noncomputable section
namespace V13.Orbit
variable {ι : Type} {s : Finset ι} {v : ι → E} {p : ι → ι} {q : ι → ℝ} {r : ι}
    {a b c : E}

def mix (v : ι → E) (p : ι → ι) (u z : E) (i : ι) :=
  inner ℝ u (spoke v i)*inner ℝ z (v i-v (p i)) +
    inner ℝ z (spoke v i)*inner ℝ u (v i-v (p i))

def fiveTerms (v : ι → E) (p : ι → ι) (a b c : E) (i : ι) : Coord →ₗ[ℝ] ℝ where
  toFun t := t 0 * loss v p a i + t 1 * mix v p a b i + t 2 * mix v p a c i +
    t 3 * mix v p b c i + t 4 * loss v p c i
  map_add' := by intro x y;simp only [Pi.add_apply];ring
  map_smul' := by intro x y;simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul];ring

def activeOnly (v : ι → E) (r : ι) (p : ι → ι) (a b : E) (i : ι) :=
  i ≠ r ∧ testRow v p i (shadow a b) = 0

/-- Four real variables are enough, with one inequality per projected
equality. No conditions from strictly allowed steps enter the LP. -/
def heightLP (v : ι → E) (r : ι) (p : ι → ι) (a b c : E) :=
  ∃ A B C D : ℝ, ∀ i, activeOnly v r p a b i →
    A * loss v p a i + B * mix v p a b i + C * mix v p a c i +
    D * mix v p b c i + loss v p c i ≤ 0

theorem sumTerms (v : ι → E) (p : ι → ι) (a b c : E) (s : Finset ι)
    (q : ι → ℝ) (t : Coord) :
    (∑ i ∈ s, q i * fiveTerms v p a b c i t) =
    t 0 * Q v p s q a + t 1 * B v p s q a b + t 2 * B v p s q a c +
    t 3 * B v p s q b c + t 4 * Q v p s q c := by
  unfold Q B
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [fiveTerms,LinearMap.coe_mk,AddHom.coe_mk,mix]
  ring

theorem normalizeSlope (t : Coord) (k : 0 < t 4)
    (h : ∀ i, activeOnly v r p a b i → fiveTerms v p a b c i t ≤ 0) :
    heightLP v r p a b c := by
  refine ⟨t 0/t 4,t 1/t 4,t 2/t 4,t 3/t 4,fun i hi => ?_⟩
  have le : t 0*loss v p a i + t 1*mix v p a b i + t 2*mix v p a c i +
      t 3*mix v p b c i + t 4*loss v p c i ≤ 0 := h i hi
  field_simp
  linarith only [le]

theorem heightIncompatible (test : heightLP v r p a b c) (ob : vertical v r p a b c) : False := by
  obtain ⟨A₀,A₁,A₂,A₃,ineq⟩ := test
  obtain ⟨t,w,_,act,qa,ab,ac,bc,pos⟩ := ob
  let z : Coord := ![A₀,A₁,A₂,A₃,1]
  have all (i) (hi : i ∈ t) : fiveTerms v p a b c i z ≤ 0 := by
    have raw := ineq i ⟨(act i hi).1,(act i hi).2.1⟩
    simpa [fiveTerms,z,Fin.ext_iff] using raw
  have le := Finset.sum_nonpos (s:=t) fun i hi =>
    mul_nonpos_of_nonneg_of_nonpos (act i hi).2.2 (all i hi)
  rw [sumTerms,qa,ab,ac,bc,show z 4 = 1 by rfl] at le
  linarith only [le,pos]

theorem heightDual [Fintype ι] (fail : ¬heightLP v r p a b c) :
    vertical v r p a b c := by
  classical
  let T := Finset.univ.filter (activeOnly v r p a b)
  have mem (i) : i ∈ T ↔ activeOnly v r p a b i := by simp [T]
  let f := fiveTerms v p a b c
  have no (t : Coord) (ok : Halfspace.accepts T f t) : (LinearMap.proj 4 : Coord →ₗ[ℝ] ℝ) t ≤ 0 := by
    exact le_of_not_gt fun k => fail (normalizeSlope t k (fun i e => ok i ((mem i).mpr e)))
  obtain ⟨s,sub,size,q,nn,eq⟩ := Halfspace.sparse T f _ no
  have val (x y z u w : ℝ) : w =
      x * Q v p s q a + y * B v p s q a b + z * B v p s q a c +
      u * B v p s q b c + w * Q v p s q c := by
    exact (eq ![x,y,z,u,w]).trans (sumTerms v p a b c s q ![x,y,z,u,w])
  refine ⟨s,q,by simpa [Coord,Module.finrank_pi] using size,fun i hi => ?_,?_,?_,?_,?_,?_⟩
  · have e := (mem i).mp (sub hi)
    exact ⟨e.1,e.2,nn i hi⟩
  · linarith only [val 1 0 0 0 0]
  · linarith only [val 0 1 0 0 0]
  · linarith only [val 0 0 1 0 0]
  · linarith only [val 0 0 0 1 0]
  · linarith only [val 0 0 0 0 1]

theorem linearLift [Fintype ι] (span : generates a b c) (nz : a ≠ 0)
    (ok : flatSteps v r p a b) : ¬excludes v r p ↔ heightLP v r p a b c := by
  rw [vertical_iff span nz ok]
  exact ⟨fun no => by_contra fun bad => no (heightDual bad),
    fun test bad => heightIncompatible test bad⟩

theorem planeLP [Fintype ι] (h : Shape v) (diff : ∀ i, i ≠ r → p i ≠ i)
    (span : generates a b c) (nz : a ≠ 0) (ok : flatSteps v r p a b) :
    (∃ L : E ≃ₗ[ℝ] E, works (L ∘ v) r p) ↔ heightLP v r p a b c := by
  rw [← linearLift span nz ok,← six_iff h diff]
  push Not
  rfl

theorem fromHeightLP [Fintype ι] (bx : box v r) (tree : rooted r p)
    (span : generates a b c) (nz : a ≠ 0) (ok : flatSteps v r p a b)
    (sat : heightLP v r p a b c) : ∃ m ≤ Fintype.card ι, attainable m :=
  recover bx tree ((linearLift span nz ok).mpr sat)

end V13.Orbit

open V13 V13.Orbit
#check V13.Orbit.planeLP
#check V13.Orbit.fromHeightLP
#print V13.Orbit.heightLP
#print V13.Orbit.activeOnly
#print V13.Orbit.vertical
#print axioms V13.Orbit.standardBasis
#print axioms V13.Orbit.zeroMixed
#print axioms V13.Orbit.vertical_iff
#print axioms V13.Orbit.heightDual
#print axioms V13.Orbit.heightIncompatible
#print axioms V13.Orbit.linearLift
#print axioms V13.Orbit.planeLP
#print axioms V13.Orbit.fromHeightLP
