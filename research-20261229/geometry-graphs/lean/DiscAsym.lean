import DiscSupport

/-! The real subfamily has no centre of symmetry anywhere in the plane.
This proof uses support information, not evaluation of the moments. -/
noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace AreaChart.Disc

def Symmetric {V : Type*} [AddCommGroup V] (K : Set V) : Prop :=
  ∃ p : V, ∀ z ∈ K, p+p-z ∈ K

theorem no_centre (s : Set ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (h1 : 1 ∈ s) (hI : Complex.I ∈ s) (hn : -Complex.I ∈ s)
    {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/500) :
    ¬ Symmetric (realChart a '' s) := by
  rintro ⟨p,hp⟩
  obtain ⟨x,hx,hxe⟩ := hp _ (mem_image_of_mem (realChart a) h1)
  have hpx : a ≤ p.re := by
    have he := left a ha hb (hs x hx)
    rw [hxe,Complex.sub_re,Complex.add_re,(coordinates a _).1] at he
    norm_num at he
    linarith
  have hI22 : Complex.I^22 = -1 := by
    rw [show (22:ℕ) = 4*5+2 by rfl,pow_add,pow_mul,Complex.I_pow_four,Complex.I_sq]
    norm_num
  have hm22 : (-Complex.I)^22 = -1 := by rw [Even.neg_pow (by decide : Even 22),hI22]
  obtain ⟨y,hy,hye⟩ := hp _ (mem_image_of_mem (realChart a) hI)
  obtain ⟨z,hz,hze⟩ := hp _ (mem_image_of_mem (realChart a) hn)
  have hxr : a < (realChart a y).re := by
    rw [hye,Complex.sub_re,Complex.add_re,(coordinates a _).1,hI22]
    norm_num
    linarith
  have hzr : a < (realChart a z).re := by
    rw [hze,Complex.sub_re,Complex.add_re,(coordinates a _).1,hm22]
    norm_num
    linarith
  have hyl := low a ha hb (hs y hy) hxr
  have hzu := high a ha hb (hs z hz) hzr
  rw [hye,Complex.sub_im,Complex.add_im,(coordinates a _).2,hI22] at hyl
  rw [hze,Complex.sub_im,Complex.add_im,(coordinates a _).2,hm22] at hzu
  norm_num at hyl hzu
  linarith

theorem asymmetric (e : Coordinates) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/500) :
    ¬ Symmetric (body e 60 (1/100000) 22 (a:ℂ)) := by
  have hI : Complex.I^60 = 1 := by
    rw [show (60:ℕ) = 4*15 by rfl,pow_mul,Complex.I_pow_four,one_pow]
  have hn : (-Complex.I)^60 = 1 := by
    rw [Even.neg_pow (by decide : Even 60),hI]
  have h := no_centre (zone 60 (1/100000)) (fun _ hz => hz.1)
    (by norm_num [zone,potential]) (by norm_num [zone,potential,hI])
    (by norm_num [zone,potential,hn]) ha hb
  rintro ⟨p,hp⟩
  apply h
  refine ⟨e.symm p,?_⟩
  intro z hz
  obtain ⟨t,ht,he⟩ := hp _ (mem_image_of_mem e hz)
  have hw : e.symm p + e.symm p - z = t := by
    apply e.injective
    rw [map_sub,map_add,e.apply_symm_apply,he]
  rwa [hw]

/-- A completely specified asymmetric class at the original sharp
threshold. No geometric assumption on an unknown image is needed. -/
theorem all_asymmetric (e : Coordinates) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/500) :
    let K := body e 60 (1/100000) 22 (a:ℂ)
    IsConvexBody K ∧ ¬Symmetric K ∧
      ∀ n : ℕ, 3 ≤ n → CompletelyMixable n (uniformOn K) := by
  have h := explicit_all e (a:ℂ) (by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha])
  exact ⟨h.1,asymmetric e ha hb,h.2⟩

#print axioms no_centre
#print axioms all_asymmetric
end AreaChart.Disc
