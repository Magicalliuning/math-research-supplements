import Tangent
import Bridge
namespace Pyramid.Kernel
def Bounds (F : Line) (v : Row) : Prop :=
  match v with
  | none => False
  | some (p,q) => F.atZ 0 ≤ (p:ℝ)/D ∧ F.atZ 1 ≤ (q:ℝ)/D

theorem pair_sound (F : Line) (p q C c : ℤ) (v : Row) (L R : Ray)
    (rho t ca ct : ℝ) (ht : 0 ≤ t) (hr : 0 < rho)
    (h : pairOK L R C c (some (p,q)) v = true)
    (hl : (lower L:ℝ)/D ≤ rho) (hu : rho ≤ (R.hi:ℝ)/D)
    (hu' : R.hi ≤ D) (hl' : 1/3 ≤ rho)
    (htl : (R.tl:ℝ)/D ≤ t) (htu : t ≤ (L.tu:ℝ)/D)
    (hca : (c:ℝ)/D ≤ ca) (hct : (C:ℝ)/D ≤ ct)
    (hp : F.atZ 0 ≤ (p:ℝ)/D) (hq : F.atZ 1 ≤ (q:ℝ)/D) :
    Bounds (nextLine F rho t ca ct hr ht) v := by
  have hD := Dpos
  have hR : D ≤ 3*R.hi := by
    have hm := (le_div_iff₀ hD).mp (hl'.trans hu)
    have ht' : (D:ℝ) ≤ 3*R.hi := by linarith
    exact_mod_cast ht'
  have hrI : 0 < R.hi := by unfold D at hR; omega
  have hlI := lower_pos L
  simp only [pairOK,not_lt.mpr hR,if_false] at h
  cases v with
  | none => contradiction
  | some dest =>
    obtain ⟨a,b⟩ := dest
    let e := if 0 ≤ c then R.hi else lower L
    have he : 0 < e := by unfold e; split <;> assumption
    have he' : (0:ℝ) < e := by exact_mod_cast he
    have hL : (0:ℝ) < (lower L:ℝ)/D := div_pos (by exact_mod_cast hlI) hD
    have hu1 : (R.hi:ℝ)/D ≤ 1 := (div_le_one hD).mpr (by exact_mod_cast hu')
    have hn : (0:ℝ) ≤ R.hi / (D:ℝ) := hr.le.trans hu
    have e1 : divLo ((c:ℝ)/D) ((lower L:ℝ)/D) ((R.hi:ℝ)/D) = (c:ℝ)/e := by
      have heq : (0 ≤ (c:ℝ)/D) ↔ 0 ≤ c := by
        rw [le_div_iff₀ hD,zero_mul]
        norm_cast
      have heq' : (if 0 ≤ c then (R.hi:ℝ)/D else (lower L:ℝ)/D) = (e:ℝ)/D := by
        unfold e; split <;> simp [*]
      simp only [divLo,heq,heq']
      field_simp
    rw [Bool.and_eq_true] at h
    have k0 := knot_sound _ _ _ _ e (p*D) (-C*e-c*D) a hlI hrI he h.1
    have k1 := knot_sound _ _ _ _ e (p*(D-R.hi)+q*R.hi) ((D-C)*e-c*D) b hlI hrI he h.2
    constructor
    · apply le_trans _ k0
      apply row_step F rho t ca ct 0 _ _ _ _ _ _ _ _ hL hl hu ht htl htu hca hct le_rfl
      · rw [zero_mul]
        apply hp.trans_eq
        push_cast
        field_simp
      · rw [e1]
        push_cast
        field_simp
        linarith
    · apply le_trans _ k1
      apply row_step F rho t ca ct 1 _ _ _ _ _ _ _ _ hL hl hu ht htl htu hca hct zero_le_one
      · have hk := chord F 0 1 _ _ _ _ hp hq hn hu1 (by simp : 1*((R.hi:ℝ)/D) ≤
            (1-(R.hi:ℝ)/D)*0+(R.hi:ℝ)/D*1)
        apply hk.trans_eq
        push_cast
        field_simp
      · rw [e1]
        push_cast
        field_simp
        linarith

#print axioms pair_sound
end Pyramid.Kernel
