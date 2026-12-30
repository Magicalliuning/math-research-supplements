import Cone
import LandingGeometry

/-!
A finite region and explicit bounds for all signed balance certificates.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
For the true landing bound we use HalfPlane.growth of @joaotiagojose.
-/
noncomputable section
namespace RotorCone
open Finset RotorCycles OMA.S_oeis_a402155
open RotorDual (Pt)

variable {n : ℕ} {z : ZTable}

/-- No nonsource site can have a strictly larger value than the source,
even without an assumed firing history. -/
theorem source_max (hz : Balanced n z) (v : Pt) : z v ≤ z (0,1) := by
  by_contra! hv
  obtain ⟨S,hS⟩ := hz.1
  have hn := nonnegative hz (0,1)
  obtain ⟨w,hw,hmax⟩ := exists_max_image S z ⟨v,hS v (by omega)⟩
  let m := z w
  have hbig : z (0,1) < m := hv.trans_le (hmax _ (hS v (by omega)))
  have hm : 0 < m := hn.trans_lt hbig
  have high (p : Pt) : z p ≤ m := by
    by_cases e : z p=0
    · omega
    exact hmax _ (hS p e)
  let A := S.filter (fun p => z p=m)
  obtain ⟨⟨x,y⟩,h,far⟩ := exists_max_image A (lead m)
    ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  have eq := (mem_filter.mp h).2
  have hy : 1 ≤ y := by
    by_contra! t
    have := hz.2.1 (x,y) (show y ≤ 0 by omega)
    omega
  have ne : (x,y) ≠ ((0,1):Pt) := by
    intro a;rw [a] at eq;omega
  have bal : m = ZA z x y := by
    have t := hz.2.2 x y hy
    rw [eq,injection,if_neg ne,zero_add] at t
    exact t
  have no (p : Pt) (e : z p=m) (g : lead m (x,y) < lead m p) : False :=
    (far p (mem_filter.mpr ⟨hS _ (by omega),e⟩)).not_gt g
  rcases max_step m (z (x,y+1)) (z (x-1,y)) (z (x,y-1)) (z (x+1,y))
      hm (high _) (high _) (Or.inl (high _)) (high _) bal with ⟨r,e⟩|⟨r,e⟩|⟨r,e⟩|⟨r,e⟩
  · exact no _ e (by simp [lead,r])
  · exact no _ e (by simp [lead,r])
  · exact no _ e (by simp [lead,r])
  · exact no _ e (by simp [lead,r])

theorem bounds (hz : Balanced n z) (v : Pt) :
    0 ≤ z v ∧ z v ≤ z (0,1) ∧ z (0,1) ≤ 4*c n 0 ∧ (c n 0:ℤ) ≤ n := by
  have c0 : c n 0 ≤ n := by
    unfold c
    exact card_le_card (filter_subset _ _) |>.trans (by rw [Nat.card_Icc];omega)
  have e := boundary_count hz 0
  exact ⟨nonnegative hz v,source_max hz v,by omega,by omega⟩

def radius (n : ℕ) := Nat.sqrt (24*n)
def allowed (n : ℕ) (v : Pt) : Prop :=
  1 ≤ v.2 ∧ -(radius n:ℤ) ≤ v.1 ∧ v.1+v.2-1 ≤ radius n

lemma landing_bound {x : ℤ} (h : 0 < c n x) : |x| ≤ (radius n:ℤ) := by
  obtain ⟨i,hi⟩ := card_pos.mp h
  obtain ⟨m,e⟩ := mem_filter.mp hi
  obtain ⟨a,b⟩ := mem_Icc.mp m
  obtain ⟨_,_,_,_,f,_⟩ := HalfPlane.growth (N := i) a
  rw [e] at f
  have g : |x| * |x| ≤ 24*(n:ℤ) := by rw [← sq,sq_abs];omega
  rw [← Int.natCast_natAbs] at g ⊢
  have k : x.natAbs * x.natAbs ≤ 24*n := by exact_mod_cast g
  exact_mod_cast (show x.natAbs ≤ radius n from Nat.le_sqrt.mpr k)

theorem in_cone (hz : Balanced n z) (v : Pt) (h : z v ≠ 0) : allowed n v := by
  rcases v with ⟨x,y⟩
  have hy : 1 ≤ y := by
    by_contra! a
    exact h (hz.2.1 _ (show y ≤ 0 by omega))
  have a := nonnegative hz (x,y)
  obtain ⟨b,c⟩ := footprint hz hy (show 0 < z (x,y) by omega)
  exact ⟨hy,(abs_le.mp (landing_bound b)).1,(abs_le.mp (landing_bound c)).2⟩

theorem cap_digit {H : ℕ} {d : ZTable} (h : Decode n H d) {v : Pt} (hd : d v ≠ 0) :
    allowed n v := by
  apply in_cone (decode_balanced h) v
  have := h.1.1 v
  unfold guess
  omega

theorem bounded_support (n : ℕ) :
    ∃ S : Finset Pt, ∀ z, Balanced n z → ∀ p, z p ≠ 0 → p ∈ S := by
  let b := (radius n:ℤ)
  refine ⟨Icc (-b) b ×ˢ Icc 1 (2*b+1),fun z hz p hp => ?_⟩
  have h := in_cone hz p hp
  simp only [allowed] at h
  simp only [mem_product,mem_Icc,b]
  omega

end RotorCone
end
#print axioms RotorCone.source_max
#print axioms RotorCone.bounds
#print axioms RotorCone.in_cone
#print axioms RotorCone.cap_digit
