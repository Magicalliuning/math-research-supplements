import Window
open V13.Gram V13.Orbit
noncomputable section
namespace V13.Tube

variable {v : Labels → E} {X : Fin 3 → E} {P : Data}

def approx (v : Labels → E) (P : Data) (X : Fin 3 → E) :=
  fits v P X 3 ∧ ∀ i, short (P i) 100000

theorem deviation (h : approx v P X) (i : Labels) :
    |‖spoke v i‖^2-‖lin X (P i)‖^2| ≤ 600009*(size X)^2 := by
  have qi := h.1 i
  have q := bound X (h.2 i)
  norm_num at qi q
  have f := sizeNN X
  have m := (abs_norm_sub_norm_le _ _).trans qi
  have a := (abs_le.mp m).2
  have hi : ‖spoke v i‖+‖lin X (P i)‖ ≤ 200003*size X := by linarith
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (mul_le_mul hi m (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

def pieces (P : Data) (r : Labels) (e : Arc) : Mat 3 :=
  let i := e.1
  let j := e.2.1
  let M := if i = j then minus (prod (P i,P i)) (prod (P r,P r))
    else prod (P i,P i-P j)
  minus M (scale 2400040 unitMat)

def comboMat (P : Data) (r : Labels) : List Arc → Mat 3
  | [] => fun _ _ => 0
  | e::l => plus (scale e.2.2 (pieces P r e)) (comboMat P r l)

def validPair (v : Labels → E) (r : Labels) (e : Arc) :=
  if e.1 = e.2.1 then ‖spoke v e.1‖ ≤ ‖spoke v r‖
  else blocked (centroid (hull v)) (v e.1) (v e.2.1)

theorem term (h : approx v P X) (r : Labels) (e : Arc) (m : validPair v r e) :
    form X (pieces P r e) ≤ 0 := by
  rcases e with ⟨i,j,w⟩
  simp only [pieces,subForm,scaleForm,Int.cast_ofNat,diagEnergy]
  simp only [validPair] at m
  split at m
  · rename_i same;subst j
    rw [if_pos rfl,subForm,value,value]
    simp only [real_inner_self_eq_norm_sq]
    have a := pow_le_pow_left₀ (norm_nonneg _) m 2
    linarith only [a,(abs_le.mp (deviation h i)).1,(abs_le.mp (deviation h r)).2,
      sq_nonneg (size X)]
  · rename_i ne
    rw [if_neg ne,value]
    simp only [lin_sub]
    have u := bound X (h.2 i)
    have z := bound X (h.2 j)
    have d : ‖lin X (P i)-lin X (P j)‖ ≤ 200000 * size X := by
      norm_num at u z
      linarith only [u,z,norm_sub_le (lin X (P i)) (lin X (P j))]
    have q : inner ℝ (spoke v i) (spoke v i-spoke v j) ≤ 0 := by
      rw [spoke,spoke,sub_sub_sub_cancel_right,
        show v i-v j = -(v j-v i) by abel,inner_neg_right]
      exact neg_nonpos.mpr m
    have t := error (sizeNN X) (Nat.cast_nonneg 3) u d (h.1 _) (h.1 _) q
    norm_num at t
    linarith only [t,sq_nonneg (size X)]

theorem closeList (h : approx v P X) (nz : ∃ i, X i ≠ 0) (r : Labels) (l : List Arc)
    (ok : ∀ e ∈ l, validPair v r e)
    (valid : validMatrix (comboMat P r l) = true) : False := by
  rw [validMatrix,Bool.and_eq_true,decide_eq_true_eq] at valid
  apply (pivotPositive _ valid.1 valid.2 X nz).not_ge
  clear valid
  induction l with
  | nil => simp [comboMat,form]
  | cons e l ih =>
    rw [List.forall_mem_cons] at ok
    rw [comboMat,addForm,scaleForm]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (term h r e ok.1)) (ih ok.2)

end V13.Tube
