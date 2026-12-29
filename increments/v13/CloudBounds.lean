import Branches

open V13.Gram V13.Orbit
noncomputable section
namespace V13.Tube

variable {X : Fin 3 → E} {P : Data} {r : Labels}

def nearPoint (P : Data) (X : Fin 3 → E) (i : Labels) (x : E) :=
  ‖x-lin X (P i)‖ ≤ 3*size X

theorem dev {x : E} {i : Labels} (h : nearPoint P X i x) (d : short (P i) 100000) :
    |‖x‖^2-‖lin X (P i)‖^2| ≤ 600009*(size X)^2 := by
  have q := bound X d
  norm_num at q
  have f := sizeNN X
  have m := (abs_norm_sub_norm_le _ _).trans h
  have a := (abs_le.mp m).2
  have hi : ‖x‖+‖lin X (P i)‖ ≤ 200003*size X := by linarith
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (mul_le_mul hi m (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

def possible (P : Data) (X : Fin 3 → E) (r : Labels) (i j : Labels) :=
  if i = j then ∃ x y, nearPoint P X i x ∧ nearPoint P X r y ∧ ‖x‖ ≤ ‖y‖
  else ∃ x y, nearPoint P X i x ∧ nearPoint P X j y ∧ inner ℝ x (x-y) ≤ 0

theorem nonpos (h : ∀ i, short (P i) 100000) (e : Arc)
    (m : possible P X r e.1 e.2.1) : form X (pieces P r e) ≤ 0 := by
  rcases e with ⟨i,j,w⟩
  simp only [pieces,subForm,scaleForm,Int.cast_ofNat,diagEnergy]
  simp only [possible] at m
  split at m
  · rename_i same;subst j
    obtain ⟨x,y,xi,yr,le⟩ := m
    rw [if_pos rfl,subForm,value,value]
    simp only [real_inner_self_eq_norm_sq]
    have a := pow_le_pow_left₀ (norm_nonneg _) le 2
    linarith only [a,(abs_le.mp (dev xi (h _))).1,(abs_le.mp (dev yr (h _))).2,
      sq_nonneg (size X)]
  · rename_i ne
    obtain ⟨x,y,xi,yj,le⟩ := m
    rw [if_neg ne,value]
    simp only [lin_sub]
    have u := bound X (h i)
    have z := bound X (h j)
    have d : ‖lin X (P i)-lin X (P j)‖ ≤ 200000 * size X := by
      norm_num at u z
      linarith only [u,z,norm_sub_le (lin X (P i)) (lin X (P j))]
    have t := error (sizeNN X) (by norm_num : (0:ℝ) ≤ 3) u d xi yj le
    norm_num at t
    linarith only [t,sq_nonneg (size X)]

theorem blockList (h : ∀ i, short (P i) 100000) (nz : ∃ i, X i ≠ 0) (l : List Arc)
    (ok : ∀ e ∈ l, possible P X r e.1 e.2.1)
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
      (nonpos h e ok.1)) (ih ok.2)

theorem freeBranch (h : ∀ i, short (P i) 100000) (nz : ∃ i, X i ≠ 0)
    (comp : ∀ i, possible P X r i i)
    (T : Node) (l : Links) (check : verify P r l T = true)
    (p : Labels → Labels) (tree : rooted r p)
    (w : ∀ i, i ≠ r → possible P X r i (p i))
    (sel : ∀ e ∈ l, e.1 ≠ r ∧ p e.1 = e.2) : False := by
  induction T generalizing l with
  | close s =>
    rw [verify,Bool.and_eq_true,List.all_eq_true] at check
    refine blockList h nz s ?_ check.2
    intro e he
    rcases of_decide_eq_true (check.1 e he) with eq|link
    · rw [eq];exact comp _
    obtain ⟨n,eq⟩ := sel _ link
    change p e.1 = e.2.1 at eq
    rw [← eq]
    exact w _ n
  | back i j t =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨d,down⟩ := tree
    have sub (e) (he : e ∈ l) : d e.2 < d e.1 := by
      obtain ⟨n,eq⟩ := sel e he
      rw [← eq];exact down _ n
    exact (sub (i,j) check.1).not_ge (descent d l sub j i t check.2)
  | ask i f ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at check
    apply ih (p i) _ (check.2 _ (List.mem_finRange (p i)))
    rw [List.forall_mem_cons]
    exact ⟨⟨check.1,rfl⟩,sel⟩

end V13.Tube
