import Boundary

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
namespace BerryPieces
open Polynomial Set Filter Topology
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R1_H1_R2 (between_zeros H2)
noncomputable section

variable {n : ℕ} {p r : ℚ} {S : Set ℚ[X]}

def Represents (n : ℕ) (p r : ℚ) (S : Set ℚ[X]) : Prop :=
  S.Finite ∧ (∀ P ∈ S, P.natDegree ≤ 2*n-1) ∧
  ∀ z : ℝ, 0 < z → ∃ P ∈ S, aeval z P = W n p r z

def ties (n : ℕ) (p r : ℚ) (S : Set ℚ[X]) : Set ℝ :=
  {u ∈ rootsOf S | 0 < u ∧ 1 ≤ 2*(n:ℝ)*u ∧ (r:ℝ)*u+4 ≤ u+n ∧ G n p r u = 0}

def Check (n : ℕ) (p r : ℚ) (S : Set ℚ[X]) : Prop :=
  ∀ u ∈ ties n p r S, ∀ v ∈ ties n p r S, u < v →
    (∀ w ∈ Ioo u v, w ∉ ties n p r S) → 0 ≤ G n p r ((u+v)/2)

lemma Represents.finite (h : Represents n p r S) : (ties n p r S).Finite :=
  (roots_finite h.1).subset fun _ m => m.1

lemma Represents.bound (h : Represents n p r S) {u : ℝ} (hu : u ∈ ties n p r S) :
    RootBound (2*n-1) u := by
  obtain ⟨P,hp,hne,hz⟩ := hu.1
  exact ⟨P,hne,h.2.1 _ hp,hz⟩

lemma contact (rep : Represents n p r S) (hp : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1)
    (hr : 1 < (r:ℝ)) {a b : ℝ} (ha : 0 < a) (ab : a < b)
    (lo : 1 ≤ 2*(n:ℝ)*a) (hi : (r:ℝ)*b+4 ≤ b+n) (za : G n p r a = 0)
    (zb : G n p r b = 0) (neg : ∀ z ∈ Ioo a b, G n p r z < 0) :
    a ∈ ties n p r S ∧ b ∈ ties n p r S := by
  have hr0 : 0 < (r:ℝ) := by linarith
  have hb := ha.trans ab
  have wn : ∀ z ∈ Ioo a b, W n p r z < 0 :=
    fun z hz => (W_sign n p hr0 (ha.trans hz.1)).mpr (neg z hz)
  have xa := boundary rep.1 rep.2.2 ha (W_cont n hp hp1 hr0 ha)
    (by rw [factorization,za,mul_zero]) (left_change ab wn)
  have xb := boundary rep.1 rep.2.2 hb (W_cont n hp hp1 hr0 hb)
    (by rw [factorization,zb,mul_zero]) (right_change ab wn)
  exact ⟨⟨xa,ha,lo,by nlinarith,za⟩,
    ⟨xb,hb,lo.trans (mul_le_mul_of_nonneg_left ab.le (by positivity)),hi,zb⟩⟩

lemma inside (rep : Represents n p r S) (check : Check n p r S)
    (hp : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1) (hr : 1 < (r:ℝ))
    {l x h : ℝ} (hl : 0 < l) (lx : l ≤ x) (xh : x ≤ h)
    (lo : 1 ≤ 2*(n:ℝ)*l) (hi : (r:ℝ)*h+4 ≤ h+n)
    (zl : 0 ≤ G n p r l) (zh : 0 ≤ G n p r h) : 0 ≤ G n p r x := by
  by_contra! bad
  let f := fun s => G n p r (max l s)
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (G_cont n hp hp1 (by linarith) (hl.trans_le (le_max_left l z))).comp
      (show ContinuousAt (fun y => max l y) z by fun_prop)
  have cut (z : ℝ) (e : l ≤ z) : f z=G n p r z := by unfold f; rw [max_eq_right e]
  obtain ⟨a,b,la,ax,xb,bh,za,zb,neg⟩ := between_zeros f cf lx xh
    (by rwa [cut l le_rfl]) (by rwa [cut x lx]) (by rwa [cut h (lx.trans xh)])
  have ab := ax.trans xb
  rw [cut a la] at za
  rw [cut b (la.trans ab.le)] at zb
  have small : 1 ≤ 2*(n:ℝ)*a := lo.trans (mul_le_mul_of_nonneg_left la (by positivity))
  have large : (r:ℝ)*b+4 ≤ b+n := by nlinarith
  have negG : ∀ u ∈ Ioo a b, G n p r u < 0 := by
    intro u hu
    rw [← cut u (la.trans hu.1.le)]
    exact neg u hu
  obtain ⟨ta,tb⟩ := contact rep hp hp1 hr (hl.trans_le la) ab small large za zb negG
  have chk := check a ta b tb ab (fun u hu tu => (negG u hu).ne tu.2.2.2.2)
  exact (negG ((a+b)/2) ⟨by linarith,by linarith⟩).not_ge chk

lemma test_iff (rep : Represents n p r S) (hp : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1)
    (hr : 1 < (r:ℝ)) :
    Check n p r S ↔ ∀ z : ℝ, 0 < z → 0 ≤ G n p r z := by
  have ends := OMA.solution n p r
  constructor
  · intro check z hz
    by_cases l : 2*(n:ℝ)*z ≤ 1
    · exact sub_nonneg.mpr (ends z hp hp1 hr.le hz (Or.inr (Or.inl l)))
    by_cases u : z+n ≤ r*z+4
    · exact sub_nonneg.mpr (ends z hp hp1 hr.le hz (Or.inr (Or.inr u)))
    push Not at l u
    have hn : 0 < (n:ℝ) := by nlinarith
    have rp := sub_pos.mpr hr
    let L := 1/(2*(n:ℝ))
    let U := ((n:ℝ)-4)/((r:ℝ)-1)
    have hL : 0 < L := by unfold L; positivity
    have lz : L < z := (div_lt_iff₀ (by positivity)).mpr (by linarith only [l])
    have zu : z < U := (lt_div_iff₀ rp).mpr (by linarith only [u])
    have low : 2*(n:ℝ)*L = 1 := mul_div_cancel₀ _ (by positivity)
    have high : (r:ℝ)*U+4 = U+n := by
      have e : U*((r:ℝ)-1) = n-4 := div_mul_cancel₀ _ rp.ne'
      linarith only [e]
    exact inside rep check hp hp1 hr hL lz.le zu.le low.ge high.le
      (sub_nonneg.mpr (ends L hp hp1 hr.le hL (Or.inr (Or.inl low.le))))
      (sub_nonneg.mpr (ends U hp hp1 hr.le (hz.trans zu) (Or.inr (Or.inr high.ge))))
  intro all a ha b _ ab _
  exact all _ (by linarith [ha.2.1])

theorem finite_test (n : ℕ) (p r : ℚ) (hp : 0 < (p:ℝ)) (hp1 : (p:ℝ) < 1)
    (hr : 1 < (r:ℝ)) :
    ∃ S : Set ℚ[X], Represents n p r S ∧ (ties n p r S).Finite ∧
      (∀ x ∈ ties n p r S, RootBound (2*n-1) x ∧ IsAlgebraic ℚ x) ∧
      (Check n p r S ↔ ∀ z : ℝ, 0 < z → 0 ≤ G n p r z) := by
  obtain ⟨T,hT,d,w⟩ := ray_degree n p (r:=r) (by linarith)
  have rep : Represents n p r T := ⟨hT,d,w⟩
  exact ⟨T,rep,rep.finite,fun _ hx => ⟨rep.bound hx,root_algebraic (rep.bound hx)⟩,
    test_iff rep hp hp1 hr⟩

def EveryRay : Prop :=
  ∀ (n : ℕ) (p r : ℚ), 0 < (p:ℝ) → (p:ℝ) < 1 → 1 < (r:ℝ) →
    ∃ S : Set ℚ[X], Represents n p r S ∧ Check n p r S

theorem original_iff_finite :
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    c / (c + d) ≤ a / (a + b) → pullSecond N a b c d ≤ pullFirst N a b c d) ↔ EveryRay := by
  constructor
  · intro full n p r hp hp1 hr
    obtain ⟨T,rep,_,_,iffT⟩ := finite_test n p r hp hp1 hr
    have same : OMA.R_finance_berry_two_armed_bandit_R1.H1 :=
      fun k a b c d ha hb hc hd hm he => full k a b c d ha hb hc hd hm he.ge
    exact ⟨T,rep,iffT.mpr (fun z hz => sub_nonneg.mpr (origin_ray same n p r z hp hp1 hr.le hz))⟩
  intro all
  apply original_iff_midpoint.mpr
  intro n p r _ hp hp1 hr
  dsimp only
  intro _ a b ha ab _ _ _ _
  obtain ⟨T,rep,check⟩ := all n p r hp hp1 hr
  exact (test_iff rep hp hp1 hr).mp check ((a+b)/2) (by linarith)

end
end BerryPieces
#print axioms BerryPieces.contact
#print axioms BerryPieces.test_iff
#print axioms BerryPieces.finite_test
#print axioms BerryPieces.original_iff_finite
