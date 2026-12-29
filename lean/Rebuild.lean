import PowerBasis
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def liftBeam (n : ℕ) (e f : Powers) : ℝ :=
   LS (beams n) (fun p => power f (lift3 p.1) * beam n (power e) p)
theorem entry_cast (n : ℕ) (e f : Powers) :
    (rebuildEntry n e f : ℝ) = liftBeam n e f := by
  simp only [rebuildEntry,Int.cast_list_sum,List.map_map,Function.comp_def,Int.cast_mul,
    powerZ,liftBeam,LS,beam]

theorem regroup (n : ℕ) (h : small n) (e : Powers) (x : Shape) :
    rebuild n (power e) x =
      LS (chooseN n) (fun f => power f.1 x * ((f.2:ℝ)*liftBeam n e f.1)) := by
  unfold rebuild
  simp only [pow_exp h,← LSd]
  rw [LSswap]
  refine LS_ext fun f _ => ?_
  unfold liftBeam
  rw [← LSc,← LSc]
  refine LS_ext fun p _ => ?_
  ring

theorem delta_entry {n : ℕ} (h : checkBasis n) {e : Powers}
    (he : e ∈ (chooseN n).map Prod.fst) {f : Coeff} (hf : f ∈ chooseN n) :
    (f.2:ℝ)*liftBeam n e f.1 = (scaleN n:ℝ)*(if f.1=e then 1 else 0) := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have hh := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p hp) f hf)
  rw [← entry_cast,← Int.cast_mul,hh]
  split <;> simp

theorem interp_power {n : ℕ} (hn : small n) (h : checkBasis n) (e : Powers)
    (he : total e=n) (x : Shape) : rebuild n (power e) x = (scaleN n:ℝ)*power e x := by
  have hm := keys_full hn he
  rw [regroup n hn]
  calc
    _ = LS (chooseN n) (fun f => ((scaleN n:ℝ)*power f.1 x)*(if f.1=e then 1 else 0)) := by
      refine LS_ext fun f hf => ?_
      rw [delta_entry h hm hf]
      ring
    _ = _ := delta_sum (keys_distinct hn) hm (fun t => (scaleN n:ℝ)*power t x)
theorem interp {n : ℕ} (hn : small n) (h : checkBasis n) {f : RF} (hf : Hom n f) :
    ∀ x, rebuild n f x = (scaleN n:ℝ)*f x := hf _ (rebuild_family n) (interp_power hn h)

end
end Wave.SOS

#print axioms Wave.SOS.interp
