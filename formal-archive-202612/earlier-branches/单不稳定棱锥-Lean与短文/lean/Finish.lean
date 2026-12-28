import Layer
namespace Pyramid.Kernel
open Real
theorem terminal_at (g : List Ray) (rows : List Row)
    (h : terminalOK g rows = true) (i : ℕ) (p q : ℤ)
    (hp : rows[i]? = some (some (p,q))) :
    ∃ a b, g[i]? = some a ∧ g[i+1]? = some b ∧
     (3*(-b.lo) < D ∨ (a.hi < 0 ∧
       20*((p*(D-(-b.lo))+q*(-b.lo))*D+3*(-b.lo)*(-b.lo)*a.sn) ≤ -cube D)) := by
  induction i generalizing g rows with
  | zero =>
    cases rows with
    | nil => simp at hp
    | cons r rs =>
      simp at hp
      subst r
      cases g with
      | nil => simp [terminalOK] at h
      | cons a xs =>
        cases xs with
        | nil => simp [terminalOK] at h
        | cons b ys =>
          simp only [terminalOK, Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
          exact ⟨a,b,rfl,rfl,h.1⟩
  | succ i ih =>
    cases rows with
    | nil => simp at hp
    | cons r rs =>
      simp only [List.getElem?_cons_succ] at hp
      cases g with
      | nil => simp [terminalOK] at h
      | cons a xs =>
        cases xs with
        | nil => simp [terminalOK] at h
        | cons b ys =>
          cases r with
          | none =>
            simp [terminalOK] at h
            exact ih (b::ys) rs h hp
          | some w =>
            obtain ⟨r,s⟩ := w
            simp only [terminalOK,Bool.and_eq_true] at h
            exact ih (b::ys) rs h.2 hp

theorem finish (a : Ray) (bs : List Ray) (mesh : Mesh a bs)
    (rows : List Row) (h : terminalOK (a::bs) rows = true)
    (y : ℝ) (F : Line) (ht : Tracked bs rows y F)
    (hy : 0 ≤ y) (hp : y ≤ π) (hz : 1/3 ≤ -cos y) :
    F.atZ (-cos y)+3*(-cos y)^2*sin y ≤ -(1/20) := by
  obtain ⟨i,u,_,hi,hu,hb⟩ := ht
  cases u with
  | none => contradiction
  | some pq =>
    obtain ⟨p,q⟩ := pq
    obtain ⟨A,B,hA,hB,hc⟩ := terminal_at _ _ h i p q hu
    have ha := mesh.rays i _ hA
    have hδ := delta_pos
    have hlow := hi.lo.trans hp
    rw [min_eq_right hlow] at ha
    have hu' := mesh.rays (i+1) _ hB
    have hc' := cell_cos a bs mesh i y _ hB hi hy hp
    have hZ : -cos y ≤ ((-B.lo:ℤ):ℝ)/D := by
      rw [Int.cast_neg,neg_div]
      exact neg_le_neg hc'
    have hD := Dpos
    have h1 := (le_div_iff₀ hD).mp (hz.trans hZ)
    have he : D ≤ 3*(-B.lo) := by
      have h2 : (D:ℝ) ≤ 3*((-B.lo:ℤ):ℝ) := by linarith
      exact_mod_cast h2
    obtain ⟨hneg,hs⟩ := hc.resolve_left (not_lt.mpr he)
    have htop : -B.lo ≤ D := by have := hu'.ends.1; omega
    have hsn := sin_nonneg_of_nonneg_of_le_pi hy hp
    have hsy : sin y ≤ sin (i*delta) := by
      have h0 : 0 ≤ (i:ℝ)*delta := by positivity
      have hcm := cos_le_cos_of_nonneg_of_le_pi h0 hp hi.lo
      have hn : (A.hi:ℝ) < 0 := by exact_mod_cast hneg
      have hcx := ha.hi.trans_lt (div_neg_of_neg_of_pos hn hD)
      have hsx := sin_nonneg_of_nonneg_of_le_pi h0 hlow
      nlinarith only [hsx,hsn, sin_sq_add_cos_sq (i*delta),sin_sq_add_cos_sq y,
        mul_nonneg (sub_nonneg.mpr hcm) (show 0 ≤ -cos y - cos (i*delta) by linarith)]
    exact terminal_sound p q _ _ _ _ _ hb.1 hb.2 (by linarith) hZ htop hsn
       (hsy.trans ha.sn) hs
#print axioms terminal_at
#print axioms finish
end Pyramid.Kernel
