import Mathlib

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryPieces
open Polynomial Filter Set Topology
noncomputable section

/-- On the positive axis the function takes its values from a finite
family of rational polynomials of bounded degree. No genericity needed. -/
def Family (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ S : Set ℚ[X], S.Finite ∧
    (∀ P ∈ S, P.natDegree ≤ n) ∧
    ∀ x : ℝ, 0 < x → ∃ P ∈ S, aeval x P = f x

def RootBound (n : ℕ) (x : ℝ) : Prop :=
  ∃ P : ℚ[X], P ≠ 0 ∧ P.natDegree ≤ n ∧ aeval x P = 0

variable {f g : ℝ → ℝ} {m n : ℕ}

theorem Family.congr (h : Family n f) (e : ∀ x, 0 < x → f x = g x) : Family n g := by
  obtain ⟨S,hS,d,w⟩ := h
  exact ⟨S,hS,d,fun x hx => by rw [← e x hx];exact w x hx⟩

theorem Family.raise (h : Family n f) (le : n ≤ m) : Family m f := by
  obtain ⟨S,hS,d,w⟩ := h
  exact ⟨S,hS,fun P hp => (d P hp).trans le,w⟩

theorem single (P : ℚ[X]) (hd : P.natDegree ≤ n) :
    Family n (fun x => aeval x P) := by
  exact ⟨{P},finite_singleton _,by simpa using hd,fun _ _ => ⟨P,mem_singleton _,rfl⟩⟩

lemma rat (a : ℚ) : Family 0 (fun _ => (a:ℝ)) := by
  refine (single (C a) (le_of_eq (natDegree_C a))).congr ?_
  intro x _
  simp

lemma linear (a b : ℚ) : Family 1 (fun x => (a:ℝ)*x+(b:ℝ)) := by
  refine (single (C a * X + C b) ?_).congr ?_
  · exact (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by simp)) (by simp))
  intro x _
  simp

theorem Family.add (h : Family n f) (k : Family n g) :
    Family n (fun x => f x+g x) := by
  obtain ⟨S,hS,d,w⟩ := h
  obtain ⟨T,hT,e,v⟩ := k
  refine ⟨image2 (· + ·) S T,Finite.image2 _ hS hT,?_,?_⟩
  · rintro _ ⟨P,hp,Q,hq,rfl⟩
    exact (natDegree_add_le _ _).trans (max_le (d _ hp) (e _ hq))
  intro x hx
  obtain ⟨P,hp,r⟩ := w x hx
  obtain ⟨Q,hq,s⟩ := v x hx
  exact ⟨P+Q,mem_image2.mpr ⟨P,hp,Q,hq,rfl⟩,by rw [map_add,r,s]⟩

theorem Family.sub (h : Family n f) (k : Family n g) :
    Family n (fun x => f x-g x) := by
  obtain ⟨S,hS,d,w⟩ := h
  obtain ⟨T,hT,e,v⟩ := k
  refine ⟨image2 (· - ·) S T,Finite.image2 _ hS hT,?_,?_⟩
  · rintro _ ⟨P,hp,Q,hq,rfl⟩
    exact (natDegree_sub_le _ _).trans (max_le (d _ hp) (e _ hq))
  intro x hx
  obtain ⟨P,hp,r⟩ := w x hx
  obtain ⟨Q,hq,s⟩ := v x hx
  exact ⟨P-Q,mem_image2.mpr ⟨P,hp,Q,hq,rfl⟩,by rw [map_sub,r,s]⟩

theorem Family.mul (h : Family n f) (k : Family m g) :
    Family (n+m) (fun x => f x*g x) := by
  obtain ⟨S,hS,d,w⟩ := h
  obtain ⟨T,hT,e,v⟩ := k
  refine ⟨image2 (· * ·) S T,Finite.image2 _ hS hT,?_,?_⟩
  · rintro _ ⟨P,hp,Q,hq,rfl⟩
    exact natDegree_mul_le.trans (Nat.add_le_add (d _ hp) (e _ hq))
  intro x hx
  obtain ⟨P,hp,r⟩ := w x hx
  obtain ⟨Q,hq,s⟩ := v x hx
  exact ⟨P*Q,mem_image2.mpr ⟨P,hp,Q,hq,rfl⟩,by rw [map_mul,r,s]⟩

theorem Family.clip (h : Family n f) : Family n (fun x => max (f x) 0) := by
  obtain ⟨S,hS,d,w⟩ := h
  refine ⟨insert 0 S,hS.insert _,?_,?_⟩
  · rintro P hp
    rcases mem_insert_iff.mp hp with rfl | h
    · simp
    exact d _ h
  intro x hx
  rcases le_total (f x) 0 with l|l
  · exact ⟨0,mem_insert _ _,by simp [l]⟩
  obtain ⟨P,hp,r⟩ := w x hx
  exact ⟨P,mem_insert_of_mem _ hp,r.trans (max_eq_left l).symm⟩

/-- A zero not protected by a nonzero polynomial persists in a neighborhood.
The polynomial may vary along any sequence of approaching points. -/
theorem root_or_flat (h : Family n f) {x : ℝ} (hx : 0 < x) (cf : ContinuousAt f x)
    (z : f x = 0) : RootBound n x ∨ ∀ᶠ y in 𝓝 x, f y = 0 := by
  classical
  by_cases r : RootBound n x
  · exact Or.inl r
  right
  obtain ⟨S,hS,d,w⟩ := h
  have all : ∀ᶠ y in 𝓝 x, ∀ P ∈ S, P = 0 ∨ aeval y P ≠ f y := by
    apply hS.eventually_all.mpr
    intro P hp
    by_cases zero : P = 0
    · exact Eventually.of_forall fun _ => Or.inl zero
    have nz : aeval x P - f x ≠ 0 := by
      rw [z,sub_zero]
      exact fun hz => r ⟨P,zero,d P hp,hz⟩
    have c : ContinuousAt (fun y => aeval y P - f y) x :=
      (Polynomial.continuous_aeval P).continuousAt.sub cf
    have ev := c.eventually (isOpen_compl_singleton.mem_nhds (show aeval x P-f x ∈ ({0} : Set ℝ)ᶜ from nz))
    filter_upwards [ev] with y hy
    exact Or.inr (sub_ne_zero.mp hy)
  filter_upwards [all,lt_mem_nhds hx] with y hh hy
  obtain ⟨P,hp,ey⟩ := w y hy
  have e := (hh P hp).resolve_right (not_not.mpr ey)
  rw [← ey,e,map_zero]

theorem root_algebraic (h : RootBound n (x : ℝ)) : IsAlgebraic ℚ x := by
  obtain ⟨P,hP,_,hz⟩ := h
  exact ⟨P,hP,hz⟩

end
end BerryPieces
#print axioms BerryPieces.root_or_flat
#print axioms BerryPieces.root_algebraic
