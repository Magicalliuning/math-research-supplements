import CloudCount
open Set
noncomputable section
namespace V13.Parity
open Tet

def table : Fin 3 → Fin 13 → Fin 13 :=
  ![![2,3,0,1,4,5,6,7,8,9,10,11,12],![1,0,3,2,4,5,6,7,8,9,10,11,12],id]

theorem tw : ∀ k i, table k (table k i) = i := by decide +kernel

def perm (k : Fin 3) : Equiv.Perm (Fin 13) := ⟨table k,table k,tw k,tw k⟩

def coord (p : P) : Fin 3 → ℤ := ![p.x,p.y,p.z]
theorem realCoord (p : P) (i : Fin 3) : p.vec i = (coord p i : ℝ) := by
  fin_cases i <;> rfl

def views (v w : Fin 13 → E) :=
  ∀ k : Fin 3, ∃ σ : Equiv.Perm (Fin 13), ∀ i j, j ≠ k → v i j = w (σ i) j

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
theorem same : views CloudA.pts CloudB.pts := by
  have eq : ∀ k i j, j ≠ k → coord (CloudA.vertices i) j =
      coord (CloudB.vertices (table k i)) j := by decide +kernel
  intro k
  refine ⟨perm k,fun i j n => ?_⟩
  change (CloudA.vertices i).vec j = (CloudB.vertices (table k i)).vec j
  rw [realCoord,realCoord,eq k i j n]

variable {v w : Fin 13 → E}

theorem onPlanes (h : views v w) (k : Fin 3) :
    ∃ σ : Equiv.Perm (Fin 13), ∀ u : E, u k = 0 →
      ∀ i, inner ℝ u (v i) = inner ℝ u (w (σ i)) := by
  obtain ⟨σ,s⟩ := h k
  refine ⟨σ,fun u z i => ?_⟩
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial]
  apply Finset.sum_congr rfl
  intro j _
  by_cases n : j = k
  · subst j; simp [z]
  rw [s i j n]

theorem couple (h : views v w) (i j : Fin 3) (F : ℝ → ℝ → ℝ) :
    (∑ x, F (v x i) (v x j)) = ∑ x, F (w x i) (w x j) := by
  have pick : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k,hi,hj⟩ := pick i j
  obtain ⟨σ,e⟩ := h k
  exact (Finset.sum_congr rfl (fun x _ =>
    congrArg₂ F (e x i hi) (e x j hj))).trans (Equiv.sum_comp σ (fun x => F (w x i) (w x j)))

theorem first (h : views v w) (u : E) :
    (∑ i, inner ℝ u (v i)) = ∑ i, inner ℝ u (w i) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Fin 13))]
  exact Finset.sum_congr rfl fun j _ => couple h j j (fun a _ => a*u j)

theorem second (h : views v w) (u z : E) :
    (∑ i, inner ℝ u (v i) * inner ℝ z (v i)) =
    ∑ i, inner ℝ u (w i) * inner ℝ z (w i) := by
  have source (f : Fin 13 → E) :
      (∑ i, inner ℝ u (f i) * inner ℝ z (f i)) =
      ∑ k, ∑ j, ∑ i, f i j*u j*(f i k*z k) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [source,source]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    couple h j k (fun a b => a*u j*(b*z k))

theorem counterexample : ∃ v w : Fin 13 → E, Shape v ∧ Shape w ∧
    mass (hull v) = mass (hull w) ∧ views v w ∧
    (∀ u : E, (∑ i, inner ℝ u (v i)) = ∑ i, inner ℝ u (w i)) ∧
    (∀ u z : E, (∑ i, inner ℝ u (v i) * inner ℝ z (v i)) =
      ∑ i, inner ℝ u (w i) * inner ℝ z (w i)) ∧
    centroid (hull v) ≠ centroid (hull w) ∧ count v = 5 ∧ count w = 8 :=
  ⟨CloudA.pts,CloudB.pts,CloudA.shape,CloudB.shape,sameMass,same,first same,
    second same,distinctG,five,eight⟩

end V13.Parity

#check V13.Parity.counterexample
#print V13.Parity.count
#print V13.Parity.views
#print axioms V13.Parity.onPlanes
#print axioms V13.Parity.couple
#print axioms V13.Parity.countExact
#print axioms V13.Parity.counterexample
