import Long

noncomputable section
namespace V13.Gram

variable {n : ℕ}
abbrev Row (n : ℕ) := Fin n → ℤ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ
abbrev Term (n : ℕ) := Row n × Row n

def lin (X : Fin n → E) (a : Row n) := ∑ i, (a i:ℝ) • X i
def form (X : Fin n → E) (M : Mat n) :=
  ∑ i, ∑ j, (M i j:ℝ) * inner ℝ (X i) (X j)
def prod (t : Term n) : Mat n :=
  fun i j => t.1 i * t.2 j + t.1 j * t.2 i
def one (i : Fin n) : Row n := fun j => if j = i then 1 else 0

def signed (X : Fin n → E) (t : Term n) :=
  inner ℝ (lin X t.1) (lin X t.2) ≤ 0

def combine : List (Term n) → List ℕ → Mat n
  | t::ts,q::qs => fun i j => q * prod t i j + combine ts qs i j
  | _,_ => fun _ _ => 0

def squares : List (ℕ × Row n) → Mat n
  | [] => fun _ _ => 0
  | (k,a)::l => fun i j => k * prod (a,a) i j + squares l i j

theorem bilinear (X : Fin n → E) (a b : Row n) :
    inner ℝ (lin X a) (lin X b) =
    ∑ i, ∑ j, ((a i * b j : ℤ):ℝ) * inner ℝ (X i) (X j) := by
  unfold lin
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [real_inner_smul_left,real_inner_smul_right,Int.cast_mul,mul_assoc]

theorem value (X : Fin n → E) (t : Term n) :
    form X (prod t) = 2 * inner ℝ (lin X t.1) (lin X t.2) := by
  have rev : (∑ i, ∑ j, ((t.1 j * t.2 i : ℤ):ℝ) * inner ℝ (X i) (X j)) =
      inner ℝ (lin X t.1) (lin X t.2) := by
    rw [Finset.sum_comm,bilinear]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm]
  unfold form prod
  simp only [Int.cast_add,add_mul,Finset.sum_add_distrib]
  rw [rev,← bilinear,two_mul]

theorem linear (X : Fin n → E) (t : Term n) (q : ℕ) (M : Mat n) :
    form X (fun i j => q*prod t i j + M i j) =
      q * (2 * inner ℝ (lin X t.1) (lin X t.2)) + form X M := by
  rw [← value]
  simp only [form,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

theorem negative {X : Fin n → E} {ts : List (Term n)}
    (ok : ∀ t ∈ ts, signed X t) (qs : List ℕ) :
    form X (combine ts qs) ≤ 0 := by
  induction ts generalizing qs with
  | nil => simp [form,combine]
  | cons t ts ih =>
    cases qs with
    | nil => simp [form,combine]
    | cons q qs =>
      rw [List.forall_mem_cons] at ok
      rw [combine,linear]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ok.1)) (ih ok.2 qs)

theorem squaresNN (X : Fin n → E) (l : List (ℕ × Row n)) : 0 ≤ form X (squares l) := by
  induction l with
  | nil => simp [form,squares]
  | cons t l ih =>
    obtain ⟨k,a⟩ := t
    rw [squares,linear]
    simp only [real_inner_self_eq_norm_sq]
    positivity

@[simp] theorem lin_one (X : Fin n → E) (i : Fin n) : lin X (one i) = X i := by
  simp [one,lin,ite_smul]

@[simp] theorem lin_add (X : Fin n → E) (a b : Row n) :
    lin X (a+b) = lin X a + lin X b := by
  simp [lin,add_smul,Finset.sum_add_distrib]
@[simp] theorem lin_sub (X : Fin n → E) (a b : Row n) :
    lin X (a-b) = lin X a - lin X b := by
  simp [lin,sub_smul,Finset.sum_sub_distrib]

theorem refute {X : Fin n → E} {r : Fin n} {ts : List (Term n)}
    (nr : X r ≠ 0) (ok : ∀ t ∈ ts, signed X t)
    (qs : List ℕ) (k : ℕ) (l : List (ℕ × Row n)) (pos : 0 < k)
    (eq : ∀ i j, combine ts qs i j = squares ((k,one r)::l) i j) : False := by
  have bad := negative ok qs
  rw [show combine ts qs = squares ((k,one r)::l) from funext fun i => funext (eq i),
    squares,linear] at bad
  simp only [lin_one,real_inner_self_eq_norm_sq] at bad
  have hn := norm_pos_iff.mpr nr
  exact bad.not_gt (add_pos_of_pos_of_nonneg (by positivity) (squaresNN X l))

end V13.Gram
