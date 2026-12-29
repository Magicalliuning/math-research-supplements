import FanAdjustment
import Gram

open V13.Partition
noncomputable section
namespace V13.Gram
variable {n : ℕ} {X : Fin n → E}

def plus (M N : Mat n) : Mat n := fun i j => M i j + N i j
def scale (z : ℤ) (M : Mat n) : Mat n := fun i j => z * M i j
def minus (M N : Mat n) : Mat n := plus M (scale (-1) N)
def characteristic (s : Finset (Fin n)) : Row n := fun i => if i ∈ s then 1 else 0
def diag (s : Finset (Fin n)) : Mat n := fun i j => if i = j then 2 * characteristic s i else 0
def scatter (s : Finset (Fin n)) :=
  plus (prod (characteristic s,characteristic s)) (diag s)
def cone (d : Row n) (z : ℤ) (s : Finset (Fin n)) :=
  plus (prod (d,characteristic s)) (scale z (scatter s))

theorem addForm (X : Fin n → E) (M N : Mat n) :
    form X (plus M N) = form X M + form X N := by
  simp only [form,plus,Int.cast_add,add_mul,Finset.sum_add_distrib]
theorem scaleForm (X : Fin n → E) (z : ℤ) (M : Mat n) :
    form X (scale z M) = (z:ℝ)*form X M := by
  simp only [form,scale,Int.cast_mul,mul_assoc,Finset.mul_sum]
theorem subForm (X : Fin n → E) (M N : Mat n) :
    form X (minus M N) = form X M - form X N := by
  simp [minus,addForm,scaleForm,sub_eq_add_neg]

theorem charSum (X : Fin n → E) (s : Finset (Fin n)) :
    lin X (characteristic s) = total X s := by
  unfold lin characteristic total
  simp only [apply_ite Int.cast,Int.cast_one,Int.cast_zero,ite_smul,one_smul,zero_smul]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem diagForm (X : Fin n → E) (s : Finset (Fin n)) :
    form X (diag s) = 2 * ∑ i ∈ s, ‖X i‖^2 := by
  unfold form diag characteristic
  simp only [apply_ite Int.cast,Int.cast_zero,Int.cast_ofNat,
    ite_mul,mul_ite,mul_zero,zero_mul,mul_one,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,real_inner_self_eq_norm_sq]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.mul_sum]

theorem coneForm (X : Fin n → E) (d : Row n) (z : ℤ) (s : Finset (Fin n)) :
    form X (cone d z s) = expr X (lin X d) z s := by
  unfold cone scatter
  rw [addForm,value,scaleForm,addForm,value,diagForm]
  simp only [charSum,real_inner_self_eq_norm_sq,expr,radial]
  ring

def positive (X : Fin n → E) (M : Mat n) := 0 < form X M

theorem confirm {r : Fin n} (nz : X r ≠ 0) {ts : List (Term n)}
    (ok : ∀ t ∈ ts, signed X t) (M : Mat n)
    (qs : List ℕ) (d k : ℕ) (L : List (ℕ × Row n)) (hd : 0 < d) (hk : 0 < k)
    (eq : ∀ i j, scale d (plus M (combine ts qs)) i j = squares ((k,one r)::L) i j) :
    positive X M := by
  have pos : 0 < form X (squares ((k,one r)::L)) := by
    rw [squares,linear]
    simp only [lin_one,real_inner_self_eq_norm_sq]
    have h := norm_pos_iff.mpr nz
    exact add_pos_of_pos_of_nonneg (by positivity) (squaresNN X L)
  rw [← show scale d (plus M (combine ts qs)) = squares ((k,one r)::L) from
    funext fun i => funext fun j => eq i j,scaleForm,addForm] at pos
  have h := pos_of_mul_pos_right pos (show 0 ≤ ((d:ℤ):ℝ) by positivity)
  exact lt_of_lt_of_le h (add_le_of_nonpos_right (negative ok qs))

def positiveGiven (r : Fin n) (ts : List (Term n)) (M : Mat n) :=
  ∀ X : Fin n → E, X r ≠ 0 → (∀ t ∈ ts, signed X t) → positive X M

theorem check (r : Fin n) (ts : List (Term n)) (M : Mat n)
    (qs : List ℕ) (d k : ℕ) (L : List (ℕ × Row n)) (hd : 0 < d) (hk : 0 < k)
    (eq : ∀ i j, scale d (plus M (combine ts qs)) i j = squares ((k,one r)::L) i j) :
    positiveGiven r ts M :=
  fun _ nz ok => confirm nz ok M qs d k L hd hk eq

end V13.Gram
