import Coverage
import Pair

namespace Pyramid.Kernel
open Real

structure Mesh (a : Ray) (bs : List Ray) : Prop where
  span : π < (bs.length:ℝ)*delta
  rays : ∀ (k : ℕ) r, (a::bs)[k]? = some r → Encloses r (min π (k*delta))

theorem mesh_of_check (a : Ray) (bs : List Ray) (h : raysOK (a::bs) 1 0 1 = true) :
    Mesh a bs := by
  have hh := grid_sound _ 1 0 1 0 h (by norm_num) (by simp) (by simp) le_rfl
     (by linarith [pi_pos])
  simp only [zero_add,List.length_cons,Nat.add_sub_cancel] at hh
  exact ⟨hh.1,hh.2⟩

structure InCell (i : ℕ) (t : ℝ) : Prop where
  lo : i*delta ≤ t
  hi : t ≤ ((i:ℝ)+1)*delta

theorem cell_cos (a : Ray) (bs : List Ray) (mesh : Mesh a bs) (i : ℕ)
    (t : ℝ) (r : Ray) (h : bs[i]? = some r) (hc : InCell i t)
    (ht : 0 ≤ t) (hp : t ≤ π) :
    (r.lo:ℝ)/D ≤ cos t := by
  have he := mesh.rays (i+1) r h
  exact he.lo.trans (cos_le_cos_of_nonneg_of_le_pi ht (min_le_left _ _)
    (le_min hp (by simpa using hc.hi)))

theorem choose_upper (a : Ray) (bs : List Ray) (mesh : Mesh a bs)
    (i j : ℕ) (hji : j ≤ i) (r : Ray) (first : Bool)
    (x y : ℝ) (hxy : x ≤ y) (hx : InCell j x) (hy : InCell i y)
    (hf : first = true → x = 0 ∧ j = 0)
    (hR : (if first then a::bs else a::a::bs)[i-j]? = some r) :
    ∃ z, Encloses r z ∧ 0 ≤ z ∧ z ≤ y-x := by
  have hd := delta_pos
  cases first with
  | true =>
    obtain ⟨rfl,rfl⟩ := hf rfl
    simp only [if_true,Nat.sub_zero] at hR
    exact ⟨_,mesh.rays i r hR,le_min pi_pos.le (by positivity),
      (min_le_right _ _).trans (by simpa using hy.lo)⟩
  | false =>
    simp only [Bool.false_eq_true,if_false] at hR
    rcases Nat.eq_zero_or_pos (i-j) with hz|hz
    · rw [hz] at hR
      refine ⟨_,mesh.rays 0 r hR,le_min pi_pos.le (by simp),?_⟩
      simpa [min_eq_right pi_pos.le] using (show min π ((0:ℕ)*delta) ≤ y-x by
        simp [min_eq_right pi_pos.le,sub_nonneg.mpr hxy])
    · let k := i-j-1
      rw [show i-j = k+1 by unfold k; omega,List.getElem?_cons_succ] at hR
      refine ⟨_,mesh.rays k r hR,le_min pi_pos.le (by positivity),?_⟩
      apply (min_le_right _ _).trans
      have he : (i:ℝ) = k+j+1 := by exact_mod_cast (show i = k+j+1 by unfold k;omega)
      have he' := congrArg (fun u : ℝ => u*delta) he
      linarith only [hy.lo,hx.hi,he']

def Tracked (bs : List Ray) (out : List Row) (θ : ℝ) (F : Line) : Prop :=
  ∃ i v, i < bs.length ∧ InCell i θ ∧ out[i]? = some v ∧ Bounds F v

theorem layer_sound (a : Ray) (bs : List Ray) (mesh : Mesh a bs)
    (old out : List Row) (first : Bool)
    (hv : layerOK first (a::bs) old out = true)
    (x y : ℝ) (F : Line)
    (h : Tracked bs old x F) (hf : first = true → x = 0)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π)
    (hd : 1/3 ≤ cos (y-x)) (hp : 0 < cos (y-x))
    (ht : 0 ≤ sin (y-x)/cos (y-x)) :
    Tracked bs out y
      (nextLine F (cos (y-x)) (sin (y-x)/cos (y-x)) (cos x) (cos y) hp ht) := by
  obtain ⟨j,u,hj,hu,hj',hb⟩ := h
  have hδ := delta_pos
  have hf' : first = true → x = 0 ∧ j = 0 := by
    intro h'
    have he := hf h'
    refine ⟨he,?_⟩
    by_contra hne
    have hj0 : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hne
    linarith [hu.lo,mul_pos hj0 hδ]
  obtain ⟨i,hji,hi,h0,h1⟩ := cell_exists bs.length j y hj (hu.lo.trans hxy)
      (hy.trans mesh.span.le)
  have hi' : InCell i y := ⟨h0,h1⟩
  have hl := visit_length first bs (if first then a::bs else a::a::bs)
      (a::bs) out old [] hv
  have hlen : i < out.length := by simp only [List.length_cons] at hl; omega
  let v := out[i]
  have hv' : out[i]? = some v := List.getElem?_eq_getElem hlen
  have hA := List.getElem?_eq_getElem hj
  have hB := List.getElem?_eq_getElem hi
  obtain ⟨L,R,hL,hR,hpair⟩ := covers_pair first a bs out old hv i j hji v u hv' hj' _ _ hA hB
  have hca : ((if first then D else bs[j].lo : ℤ):ℝ)/D ≤ cos x := by
    split
    next e => rw [hf e,cos_zero,div_self Dpos.ne']
    next => exact cell_cos a bs mesh j x _ hA hu hx (hxy.trans hy)
  have hct := cell_cos a bs mesh i y _ hB hi' (hx.trans hxy) hy
  have hd0 : 0 ≤ y-x := sub_nonneg.mpr hxy
  have hdπ : y-x ≤ π := by linarith
  obtain ⟨z,hz,hz0,hzd⟩ := choose_upper a bs mesh i j hji R first x y hxy hu hi' hf' hR
  have hup := (cos_le_cos_of_nonneg_of_le_pi hz0 hdπ hzd).trans hz.hi
  have hw := mesh.rays ((i-j)+1) L hL
  have hturn : y-x ≤ min π (((i-j+1:ℕ):ℝ)*delta) := by
    apply le_min hdπ
    rw [Nat.cast_add,Nat.cast_sub hji,Nat.cast_one]
    linarith only [hu.lo,h1]
  have hlow := lower_cos L _ _ hw hd0 hturn (min_le_left _ _) hd
  have htl := tangent_low R _ _ hz hd0 hdπ hd hup
  have htu := tangent_high L _ _ hw hd hlow
  refine ⟨i,v,hi,hi',hv',?_⟩
  cases u with
  | none => contradiction
  | some u =>
    obtain ⟨p,q⟩ := u
    exact pair_sound F p q _ _ v L R _ _ _ _ ht hp hpair hlow hup hz.ends.2 hd htl htu
        hca hct hb.1 hb.2

#print axioms mesh_of_check
#print axioms cell_cos
#print axioms choose_upper
#print axioms layer_sound
end Pyramid.Kernel
