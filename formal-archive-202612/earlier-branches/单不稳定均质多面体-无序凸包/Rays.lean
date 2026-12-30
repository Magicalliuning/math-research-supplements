import Sites

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section


theorem coords (f : Plane →ₗ[ℝ] ℝ) (p : Plane) :
    f p = p.1*f (1,0)+p.2*f (0,1) := by
  have h : p.1 • ((1,0):Plane)+p.2 • ((0,1):Plane)=p := by ext <;> simp
  exact (congrArg f h).symm.trans (by rw [map_add,map_smul,map_smul];rfl)

theorem brackets (a b c : Plane) (f g : Plane →ₗ[ℝ] ℝ) :
    (f b-f a)*(g c-g b)-(f c-f b)*(g b-g a)=
    det a b c*(f (1,0)*g (0,1)-f (0,1)*g (1,0)) := by
  rw [coords f b,coords f a,coords f c,coords g b,coords g a,coords g c]
  simp only [det,turn,pp];ring

theorem plucker (x a b c : Plane) (f : Plane →ₗ[ℝ] ℝ) :
    det x a c*(f b-f x) = det x a b*(f c-f x)+det x b c*(f a-f x) := by
  rw [coords f b,coords f x,coords f a,coords f c]
  simp only [det,turn,pp];ring

variable {S : Set Plane} (fin : S.Finite)
def orient (a b c : sites S) := det a b c

include fin

theorem strictAt (a : sites S) :
    ∃ f : Plane →ₗ[ℝ] ℝ, ∀ b : sites S, b≠a → f a < f b := by
  obtain ⟨f,h⟩ := expose fin a.property
  exact ⟨f,fun b ne => h b b.property (fun e => ne (Subtype.ext e))⟩

theorem skew (a b c : sites S) (ab : b≠a) (bc : c≠b)
    (f : Plane →ₗ[ℝ] ℝ) (fa : f a<f b) (fc : f b≤f c) :
    det a b c ≠ 0 := by
  obtain ⟨g,h⟩ := strictAt fin b
  have p := mul_pos (sub_pos.mpr fa) (sub_pos.mpr (h c bc))
  have q := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr fc)
    (sub_nonpos.mpr (h a ab.symm).le)
  intro e
  have m := brackets a b c f g
  rw [e,zero_mul] at m
  linarith only [p,q,m]

theorem noThree (a b c : sites S) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    det a b c ≠ 0 := by
  obtain ⟨f,h⟩ := strictAt fin a
  rcases le_total (f b) (f c) with e|e
  · exact skew fin a b c ab.symm bc.symm f (h b ab.symm) e
  rw [swap]
  exact neg_ne_zero.mpr (skew fin a c b ac.symm bc f (h c ac.symm) e)

theorem advance (x a b c : sites S) (u : 0<det x a b) (v : 0<det x b c) :
    0<det x a c := by
  obtain ⟨f,h⟩ := strictAt fin x
  have p := distinct u.ne'
  have q := distinct v.ne'
  have g := plucker x a b c f
  have a1 := h a (fun e => p.1 (congrArg Subtype.val e.symm))
  have b1 := h b (fun e => q.1 (congrArg Subtype.val e.symm))
  have c1 := h c (fun e => q.2.1 (congrArg Subtype.val e.symm))
  exact pos_of_mul_pos_left (g.symm ▸ add_pos (mul_pos u (sub_pos.mpr c1))
    (mul_pos v (sub_pos.mpr a1))) (sub_pos.mpr b1).le

theorem outer (x a b c : sites S) (u : 0<det x a b) (v : 0<det x b c) :
    0<det a b c := by
  rw [cycle,cycle] at u
  rw [cycle] at v
  rw [cycle]
  exact advance fin b c x a v u

end
end Unordered
