import SupportSample
import Pivot

/-!
Dimension-independent integer certificates for a support direction
and a tree of approximate steps. All errors are expressed as multiples
of the square of the same root radius.
-/

open V13.Gram
namespace V13.Separation

variable {n : ℕ} [NeZero n]
abbrev Entry (n : ℕ) := Term n × ℤ

def link (i j : Fin n) : Entry n := ((one j,one j-one i),1)

def price (a : Row n) := ∑ j, |a j|
def fromSupport (a : Row n) (i j : Fin n) : Entry n :=
  ((a,one i + one j + one j + one j),3*price a)

def charged (D : ℕ) (e : Entry n) := minus (scale D (prod e.1))
  (scale e.2 (prod (one 0,one 0)))

def weighted (D : ℕ) : List (Entry n) → List ℕ → Mat n
  | e::es,w::ws => plus (scale w (charged D e)) (weighted D es ws)
  | _,_ => fun _ _ => 0

noncomputable section
def fits (D : ℕ) (X : Fin n → E) (e : Entry n) :=
  (D:ℝ)*inner ℝ (lin X e.1.1) (lin X e.1.2) ≤ (e.2:ℝ)*‖X 0‖^2

variable {D : ℕ} {X : Fin n → E}

theorem fits_link (dp : 0 < D) {i j : Fin n} :
    fits D X (link i j) ↔ weakEdge (X i) (X j) (1/D*‖X 0‖^2) := by
  have d : 0 < (D:ℝ) := by exact_mod_cast dp
  simp only [fits,link,lin_one,lin_sub,inner_sub_right,real_inner_self_eq_norm_sq,
    Int.cast_one,one_mul,weakEdge]
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ d,mul_comm]

theorem linBound (a : Row n) (h : radii X 0) :
    ‖lin X a‖ ≤ (price a:ℝ)*‖X 0‖ := by
  unfold lin price
  rw [Int.cast_sum,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_eq_abs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem mark (dp : 0 < D) (rad : radii X 0) (low : support X (1/D*‖X 0‖))
    (a : Row n) (i : Fin n) : ∃ j, fits D X (fromSupport a i j) := by
  have d : 0 < (D:ℝ) := by exact_mod_cast dp
  obtain ⟨j,h⟩ := low (lin X a) i
  refine ⟨j,?_⟩
  simp only [fits,fromSupport,lin_add,lin_one,inner_add_right,Int.cast_mul,Int.cast_ofNat]
  field_simp at h
  linarith only [h,mul_le_mul_of_nonneg_left (linBound a rad) (norm_nonneg (X 0))]

theorem chargeBound {e : Entry n} (h : fits D X e) : form X (charged D e) ≤ 0 := by
  rw [charged,subForm,scaleForm,scaleForm,value,value,lin_one,real_inner_self_eq_norm_sq,
    Int.cast_natCast]
  unfold fits at h
  linarith only [h]

theorem weightsBound {s : List (Entry n)} (all : ∀ e ∈ s, fits D X e) (q : List ℕ) :
    form X (weighted D s q) ≤ 0 := by
  induction s generalizing q with
  | nil => simp [weighted,form]
  | cons e s ih =>
    cases q with
    | nil => simp [weighted,form]
    | cons k q =>
      rw [List.forall_mem_cons] at all
      rw [weighted,addForm,scaleForm,Int.cast_natCast]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (chargeBound all.1)) (ih all.2 q)

theorem weightedSymm (D : ℕ) (s : List (Entry n)) (q : List ℕ) :
    ∀ i j, weighted D s q i j = weighted D s q j i := by
  induction s generalizing q with
  | nil => intros;rfl
  | cons e s ih =>
    cases q with
    | nil => intros;rfl
    | cons k q =>
      intro i j
      simp only [weighted,plus,scale,charged,minus,prod,ih q i j]
      ring

theorem ruleOut {s : List (Entry n)} (nz : X 0 ≠ 0)
    (all : ∀ e ∈ s, fits D X e) (q : List ℕ)
    (h : pivots (weighted D s q) = true) : False := by
  exact (pivotPositive _ (weightedSymm D s q) h X ⟨0,nz⟩).not_ge (weightsBound all q)

end
end V13.Separation
#print axioms V13.Separation.fits_link
#print axioms V13.Separation.mark
#print axioms V13.Separation.ruleOut
