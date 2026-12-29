import RowSwitch

/-! A common one-edge bracket, simultaneously for all (8m+1)! matching
closures. The alternating sum keeps its value on both sides. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tune
open SimpleGraph Join Matching Finset FairStates
open scoped Classical

private lemma numeric {q p u v : ℝ} (hq : 0 < q) (h0 : q ≤ 1/16)
    (hl : 1/2 + 3*q/8 ≤ p) (hh : p < 1/2 + 3*q/8 + q/64)
    (ha : p*(1-q)-q/64 ≤ u ∧ u ≤ p*(1-q))
    (hb : p*(1-q/2)-q/64 ≤ v ∧ v ≤ p*(1-q/2)) :
    1/2-q < u ∧ u < 1/2-q/16 ∧ 1/2+q/16 < v ∧ v < 1/2+q := by
  have hp : 1/2 ≤ p := by linarith
  have hp' : p ≤ 9/16 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hp hq.le
  have h2 := mul_le_mul_of_nonneg_right hp' hq.le
  constructor
  · linarith only [hl,ha.1,h2,hq]
  constructor
  · linarith only [hh,ha.2,h1,hq]
  constructor
  · linarith only [hl,hb.1,h2,hq]
  · linarith only [hh,hb.2,h1,hq]

structure Bracket (m s : ℕ) (L R : Columns (8*m)) (x y : V (8*m)) : Prop where
  different : x ≠ y
  absent : ∀ π, ¬(wire L π).Adj x y
  add : ∀ π, wire R π = wire L π ⊔ link x y
  low : ∀ π, 1/2-step m < rel (wire L π) ∧ rel (wire L π) < 1/2-step m/16
  high : ∀ π, 1/2+step m/16 < rel (wire R π) ∧ rel (wire R π) < 1/2+step m
  minL : ∀ π, s ≤ (wire L π).minDegree
  minR : ∀ π, s ≤ (wire R π).minDegree
  altL : ∀ z : ℤ, |∑ π, ε π * ((connectingCount (wire L π):ℤ) - z)| = (8*m).factorial
  altR : ∀ z : ℤ, |∑ π, ε π * ((connectingCount (wire R π):ℤ) - z)| = (8*m).factorial
  same : alt (design L) (a (8*m)) (b (8*m)) = alt (design R) (a (8*m)) (b (8*m))

theorem row_bracket {s m : ℕ} (hs : 2 ≤ s) (hb : 2^s ≤ m) (hm : 16 ≤ m) :
    ∃ L R x y, Bracket m s L R x y := by
  have sm : s ≤ m := by have := Nat.lt_two_pow_self (n:=s);omega
  have hk : 0 < 8*m := by omega
  obtain ⟨r,d,hr,hd,hl,hh⟩ := choose_digits hs hb hm
  have good (z) (hz : m ≤ z ∧ z ≤ m+1) : Admissible (8*m) (r+1) (finish d r z) := by
    refine ⟨by omega,?_⟩
    intro j hj
    unfold finish
    split
    next h => have := hd j h;omega
    next => omega
  have lo := good m (by omega)
  have hi := good (m+1) (by omega)
  let L := pattern lo
  let R := pattern hi
  let j : Fin (8*m) := ⟨r,by omega⟩
  let i : Labels (8*m) := ⟨r+m,by omega⟩
  have he : (∀ u, ∀ v : Fin (8*m), (u ∈ R v ↔ u ∈ L v ∨ (u=i ∧ v=j))) ∧
      i ∉ L j := add_last lo hi (by omega) (by omega) (by omega)
  have min (z) (hz : m ≤ z ∧ z ≤ m+1) (π) :
      s ≤ (wire (pattern (good z hz)) π).minDegree := by
    apply wire_floor _ _ _ (by omega)
    intro v
    rw [pattern_size]
    unfold finish
    split_ifs with h h'
    · exact (hd _ h').1
    · omega
    · omega
  have hp (π : Order (8*m)) :
      1/2-step m < rel (wire L π) ∧ rel (wire L π) < 1/2-step m/16 ∧
      1/2+step m/16 < rel (wire R π) ∧ rel (wire R π) < 1/2+step m := by
    have h1 := chosen_interval hm lo π
    have h2 := chosen_interval hm hi π
    rw [finish_prod] at h1 h2
    unfold keep at h1 h2
    rw [step_succ] at h2
    have hq : step m ≤ 1/16 := (step_mono (show 4 ≤ m by omega)).trans (by norm_num [step])
    exact numeric (step_pos m) hq hl hh h1 h2
  have eq : (matrix (design L) (a (8*m)) (b (8*m)) (t (8*m))).det =
      (matrix (design R) (a (8*m)) (b (8*m)) (t (8*m))).det := by
    apply same_det (pattern_regular lo) (pattern_regular hi)
    intro v
    rw [he.1,he.1]
    have e1 : (0 : Labels (8*m)) ≠ i := by
      intro h
      have : 0 = r+m := congrArg Fin.val h
      omega
    have e2 : ¬ (v.succ=i ∧ v=j) := by
      rintro ⟨h,rfl⟩
      have h' := congrArg Fin.val h
      simp only [Fin.val_succ,i,j] at h'
      omega
    simp [e1,e2,L]
  refine ⟨L,R,a (8*m) i,t (8*m) j,at_ne _ _,?_,extra_link he.1,
    fun π => ⟨(hp π).1,(hp π).2.1⟩,fun π => (hp π).2.2,
    min m (by omega), min (m+1) (by omega),
    regular_sum hk L (pattern_regular lo),regular_sum hk R (pattern_regular hi),?_⟩
  · intro π h
    have hn := (close_I (design_core L).toRows π j _).mp h.symm
    exact he.2 ((fan_a L i j).mp hn.symm)
  · rw [row_det hk (design_core L).toRows,row_det hk (design_core R).toRows,eq]

theorem bracket_excludes (m s : ℕ) {L R : Columns (8*m)} {x y}
    (h : Bracket m s L R x y) (π : Order (8*m)) :
    ¬IsHalfConnected (wire L π) ∧ ¬IsHalfConnected (wire R π) := by
  rw [half,half]
  exact ⟨ne_of_lt (by linarith only [(h.low π).2,step_pos m]),
    ne_of_gt (by linarith only [(h.high π).1,step_pos m])⟩

#check row_bracket
#print axioms row_bracket
#print axioms bracket_excludes
end OMA.S_half_connected_spanning_subgraphs.Tune
