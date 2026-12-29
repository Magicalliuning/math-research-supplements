import Readout
import Accounting

/-!
Acyclicity at the actual stopping times, including the unvisited sites.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
The stopping times, stack formulas and return proof in Readout.lean use
@kamn's PR 188176. See that file for the original credits.
-/
noncomputable section
namespace RotorDual
open Finset Compass RotorDepartures RotorOdometer RotorReturns RotorCycles
open OMA.S_oeis_a402155

def U (n : ℕ) := row (stopTime n)
def flow (n : ℕ) := J (U n)

def stamp (R : ℤ) (v : Pt) : ℕ → ℤ
  | 0 => -R-v.1
  | t+1 => if (st t).pos = v then (t:ℤ)+1 else stamp R v t

theorem last_spec (R : ℤ) (v : Pt) (T : ℕ) :
    (dep T v = 0 ∧ stamp R v T = -R-v.1) ∨
    ∃ t < T, (st t).pos = v ∧ dep T v = dep t v + 1 ∧ stamp R v T = (t:ℤ)+1 := by
  induction T with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ T ih =>
    by_cases h : (st T).pos = v
    · exact Or.inr ⟨T,by omega,h,by simp [dep,Nat.count_succ,h],by simp [stamp,h]⟩
    · rw [show dep (T+1) v = dep T v by simp [dep,Nat.count_succ,h],stamp,if_neg h]
      rcases ih with a|⟨t,ht,x,y,z⟩
      · exact Or.inl a
      · exact Or.inr ⟨t,by omega,x,y,z⟩

theorem stamp_ge (R : ℤ) {v : Pt} {t T : ℕ} (ht : t < T) (h : (st t).pos = v) :
    (t:ℤ)+1 ≤ stamp R v T := by
  induction T with
  | zero => omega
  | succ T ih =>
    rw [stamp]
    split
    · omega
    · rename_i ne
      have neq : t ≠ T := fun eq => ne (eq ▸ h)
      exact ih (by omega)

lemma step_last (t : ℕ) {v : Pt} (hv : 1 ≤ v.2) (h : (st t).pos = v) :
    (st (t+1)).pos = neighbor v (lastDir true (dep t v+1)) := by
  have hz : v.2 ≠ 0 := by omega
  rw [next_eq,step,if_neg (by rw [h]; exact hz)]
  simp only [h,phase_eq t v hz]
  rcases v with ⟨x,y⟩
  have hn := Nat.mod_lt (dep t (x,y)) (by decide : 0 < 4)
  interval_cases e : dep t (x,y)%4 <;>
    simp [dir,lastDir,Nat.add_mod,neighbor,e,Prod.mk_add_mk,sub_eq_add_neg]

theorem ordered (n : ℕ) (R : ℤ) :
    Ranked R (fun v => lastDir true (U n v)) (fun v => stamp R v (stopTime n)) := by
  intro v hv hw
  dsimp only at hw ⊢
  have hy : 1 ≤ v.2 := (mem_Icc.mp (mem_product.mp hv).2).1
  have eu : U n v = dep (stopTime n) v := if_pos hy
  rcases last_spec R v (stopTime n) with ⟨hd,hs⟩|⟨t,ht,h,hd,hs⟩
  · have w : neighbor v (lastDir true (U n v)) = (v.1-1,v.2) := by
      rw [eu,hd]; rfl
    rw [w,hs]
    have hx : 1-R ≤ v.1 := (mem_Icc.mp (mem_product.mp hv).1).1
    rcases last_spec R (v.1-1,v.2) (stopTime n) with ⟨_,e⟩|⟨j,_,_,_,e⟩
    · rw [e]; dsimp; omega
    · rw [e]; omega
  · have next : (st (t+1)).pos = neighbor v (lastDir true (U n v)) := by
      rw [eu,hd,step_last t hy h]
    have lt : t+1 < stopTime n := by
      by_contra! bad
      have eq : t+1 = stopTime n := by omega
      have hp : 1 ≤ (st (stopTime n)).pos.2 := by
        rw [← eq,next]; exact (mem_Icc.mp (mem_product.mp hw).2).1
      have hn : n ≠ 0 := by intro hn; simp [hn,stopTime] at ht
      have floor : (st (stopTime n)).pos.2 = 0 := by
        rw [stopTime,if_neg hn]
        exact Nat.nth_mem_of_infinite infinitely_many_landings _
      omega
    rw [hs]
    exact lt_of_lt_of_le (by omega) (stamp_ge R lt next)

/-- Strict gain for the actual current, without an assumed forest. -/
theorem actual_gain {n : ℕ} {R : ℤ} (hR : 1 ≤ R) (hu : Supported R (U n))
    {ψ : Pt → ℤ} (h : Vanish R ψ) {r : Pt} (hr : r ∈ faces R) :
    2 * ψ r + excess R ψ ≤ gain R (flow n) ψ :=
  strict_gain hR hu (ordered n R) h hr

theorem floor_flow (n : ℕ) (x : ℤ) :
    flow n (true,x-1,0) = (c n x : ℤ) := by
  rw [flow,southJ,sub_add_cancel]
  have h := boundary_count (actual n) x
  change ((U n (x,1):ℤ)+3)/4 = _ at h
  have a : U n (x,0) = 0 := by simp [U,row]
  norm_num [h,a]

theorem divergence (n : ℕ) (x y : ℤ) (hy : 1 ≤ y) :
    flow n (false,x,y-1) - flow n (false,x-1,y-1)
    + flow n (true,x-1,y-1) - flow n (true,x-1,y) = injection n x y := by
  let z := realTable n
  have eq := (actual n).2.2 x y hy
  have self := split_sum (z (x,y))
  simp only [flow,eastJ,southJ,sub_add_cancel]
  unfold ZA at eq
  change (z (x,y)+2)/4 - z (x+1,y)/4 - ((z (x-1,y)+2)/4 - z (x,y)/4)
      + ((z (x,y)+3)/4 - (z (x,y-1)+1)/4) -
        ((z (x,y+1)+3)/4 - (z (x,y)+1)/4) = _
  rw [add_zero] at self
  change z (x,y) = injection n x y + ((z (x,y+1)+3)/4 + (z (x-1,y)+2)/4 +
    (z (x,y-1)+1)/4 + z (x+1,y)/4) at eq
  linarith only [eq,self]

/-- Empty collar. The integer radius is a book-keeping device, never an
absorbing side condition on the walk. -/
def Fits (R : ℤ) (n : ℕ) : Prop :=
  2 ≤ R ∧ ∀ p, U n p ≠ 0 → 1-R < p.1 ∧ p.1 < R ∧ 1 ≤ p.2 ∧ p.2 < R

lemma fits_support {R : ℤ} {n : ℕ} (b : Fits R n) : Supported R (U n) := by
  intro v h
  by_contra ne
  have g := b.2 _ ne
  exact h (by simp only [verts,mem_product,mem_Icc]; omega)

theorem large (n : ℕ) : ∃ K : ℤ, ∀ R ≥ K, Fits R n := by
  obtain ⟨S,hS⟩ := (actual n).1
  let size (p : Pt) := |p.1| + |p.2| + 2
  obtain ⟨q,_,maximal⟩ := exists_max_image (insert ((0,0):Pt) S) size
    ⟨(0,0),mem_insert_self _ _⟩
  refine ⟨size q,fun R hR => ⟨?_,?_⟩⟩
  · have := maximal _ (mem_insert_self _ _)
    norm_num [size] at this hR
    omega
  · intro p hp
    have he : realTable n p ≠ 0 := by
      change (U n p:ℤ) ≠ 0
      exact_mod_cast hp
    have hy : 1 ≤ p.2 := by by_contra hn; simp [U,row,hn] at hp
    have le := (maximal p (mem_insert_of_mem (hS p he))).trans hR
    unfold size at le
    have a := le_abs_self p.1
    have b := neg_le_abs p.1
    have c := le_abs_self p.2
    omega

end RotorDual
end
#print axioms RotorDual.actual_gain
#print axioms RotorDual.floor_flow
#print axioms RotorDual.divergence
#print axioms RotorDual.large
