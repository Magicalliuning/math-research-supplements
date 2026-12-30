import Counting

noncomputable section
namespace Paired
variable {N : ℕ} {u v : Fin N} {A : Tab (Fin N)}
structure GcdShape (A : Tab (Fin N)) : Prop where
  zero : ∀ i j, i ≠ j → (A i j = 0 ↔ gcdL i j = 1)
  inj : ∀ i j k l, i ≠ j → k ≠ l → A i j = A k l → gcdL i j = gcdL k l

theorem gcdTwin (a : Anchored A u v) (f : GcdShape A) {i j : Fin N} (s : Twin A i j) :
    SameGcd i j := fun k ik jk => f.inj i k j k ik jk (a.equal s ik jk)

theorem nonbase_gcd (a : Anchored A u v) (f : GcdShape A) {i j : Fin N}
    (s : SameGcd i j) (d : ¬Base A i) : 1 < gcdL i j := by
  have h := gcdL_pos i j
  by_contra z
  have q : gcdL i j = 1 := by omega
  apply d
  intro k
  by_cases ik : i = k
  · subst k; exact a.diag i
  apply (f.zero _ _ ik).mpr
  by_cases jk : j = k
  · subst k; exact q
  have r : gcdL i k ∣ gcdL i j := Nat.dvd_gcd (gcdL_left _ _)
    (by rw [s k ik jk]; exact gcdL_left _ _)
  rw [q] at r
  exact Nat.eq_one_of_dvd_one r

theorem keep_gcd (n : N = 5 ∨ 7 ≤ N) (a : Anchored A u v) (f : GcdShape A)
    {g : Equiv.Perm (Fin N)} {t : ℝ} (ht : Sign t) (l : Law A g t) :
    Base A (g u) ∧ Base A (g v) := by
  have tw := l.twins (twinBase a.left a.right)
  suffices b : Base A (g u) from ⟨b,a.baseOfTwin b tw⟩
  by_contra bad
  have s := gcdTwin a f tw
  have d := nonbase_gcd a f s bad
  let x := g.symm u
  let y := g.symm v
  have gx : g x = u := g.apply_symm_apply _
  have nx : ¬Base A x := by
    intro b
    have v' := l.twins (twinBase b a.left)
    rw [gx] at v'
    exact bad (a.baseOfTwin a.left v')
  have sx : SameGcd x y := gcdTwin a f ((l.inv ht).twins (twinBase a.left a.right))
  have dx := nonbase_gcd a f sx nx
  obtain ⟨m,b,r⟩ := support (g.symm.injective.ne a.uv) sx dx
  have xu : x ≠ u := by intro e; exact nx (e ▸ a.left)
  have xv : x ≠ v := by intro e; exact nx (e ▸ a.right)
  have uv := g.injective.ne a.uv
  have all (k : Fin N) : m ∣ num k ∨ gcdL (g u) (g v) ∣ num (g k) := by
    by_cases uk : u = k
    · subst k; exact Or.inr (gcdL_left _ _)
    by_cases vk : v = k
    · subst k; exact Or.inr (gcdL_right _ _)
    by_cases xk : x = k
    · subst k
      have h := Nat.le_of_dvd (num_pos _) (gcdL_left x y)
      exact Or.inl (r x (by rw [gcdL,Nat.gcd_self]; exact lt_of_lt_of_le dx h))
    by_cases q : 1 < gcdL x k
    · exact Or.inl (r k q)
    have z := (f.zero x k xk).mpr (by have := gcdL_pos x k; omega)
    have w := l x u k v ⟨xk,xv,uk,a.uv⟩
    rw [base_rect a.toGood a.left a.right, z, mul_zero, gx, rect,a.left,a.left] at w
    have eq := f.inj _ _ _ _ uv (g.injective.ne uk) (by linarith)
    rw [eq]
    exact Or.inr (gcdL_right _ _)
  obtain ⟨n8,d2⟩ := cover n g b d all
  rcases lt_or_gt_of_ne (num_inj.ne uv) with lt|gt
  · exact no_two_ordered n8 s lt d2
  · exact no_two_ordered n8 s.symm gt ((gcdL_sym _ _).trans d2)

def gcdTable (N : ℕ) (f : ℕ → ℝ) : Tab (Fin N) :=
  fun i j => if i = j then 0 else f (gcdL i j)

def Distinct (N : ℕ) (f : ℕ → ℝ) := Set.InjOn f (Set.Icc 1 (N/2))
def Extreme (N : ℕ) (f : ℕ → ℝ) := (∀ k, 2 ≤ k → k ≤ N/2 → f 1 < f k) ∨
  (∀ k, 2 ≤ k → k ≤ N/2 → f k < f 1)
def FixGcd (g : Equiv.Perm (Fin N)) := ∀ i j, i ≠ j → gcdL (g i) (g j) = gcdL i j

theorem gcdGood (N : ℕ) (f : ℕ → ℝ) : Good (gcdTable N f) := by
  constructor
  · intro i j; simp only [gcdTable,eq_comm (a:=j) (b:=i),gcdL_sym j i]
  · simp [gcdTable]

theorem shape (n : 5 ≤ N) {f : ℕ → ℝ} (d : Distinct N f) (z : f 1 = 0) :
    GcdShape (gcdTable N f) := by
  have mem (i j : Fin N) (ne : i ≠ j) : gcdL i j ∈ Set.Icc 1 (N/2) :=
    ⟨gcdL_pos _ _,gcdL_le ne⟩
  constructor
  · intro i j ne
    rw [gcdTable,if_neg ne,← z]
    exact ⟨fun h => d (mem i j ne) ⟨le_rfl,by omega⟩ h,congrArg f⟩
  · intro i j k l ij kl
    rw [gcdTable,gcdTable,if_neg ij,if_neg kl]
    exact d (mem i j ij) (mem k l kl)

theorem gcdAnchors (n : 5 ≤ N) {f : ℕ → ℝ} (z : f 1 = 0)
    (pos : ∀ k, 2 ≤ k → k ≤ N/2 → 0 < f k) :
    ∃ u v, Anchored (gcdTable N f) u v := by
  obtain ⟨u,hu⟩ := exists_num (by decide : 0 < 1) (show 1 ≤ N by omega)
  obtain ⟨p,hp,gt,le⟩ := Nat.exists_prime_lt_and_le_two_mul (N/2) (by omega)
  obtain ⟨v,hv⟩ := exists_num hp.pos (show p ≤ N by omega)
  have uv : u ≠ v := by intro e; rw [e,hv] at hu; omega
  refine ⟨u,v,gcdGood _ _,uv,?_,?_,?_,?_⟩
  · intro j
    simp [gcdTable,gcdL,hu,z]
  · intro j
    by_cases e : v = j
    · subst j; exact (gcdGood N f).diag _
    have q := gcdL_left v j
    rw [hv] at q
    have w := (hp.eq_one_or_self_of_dvd _ q).resolve_right (by have := gcdL_le e; omega)
    simp [gcdTable,e,w,z]
  · intro i j
    by_cases ij : i = j
    · simp [gcdTable,ij]
    rw [gcdTable, if_neg ij]
    by_cases w : gcdL i j = 1
    · rw [w,z]
    exact (pos _ (by have := gcdL_pos i j; omega) (gcdL_le ij)).le
  · obtain ⟨i,hi⟩ := exists_num (by decide : 0 < 2) (show 2 ≤ N by omega)
    obtain ⟨j,hj⟩ := exists_num (by decide : 0 < 4) (show 4 ≤ N by omega)
    have ij : i ≠ j := by intro e; rw [e,hj] at hi; omega
    refine ⟨i,j,?_⟩
    rw [gcdTable,if_neg ij,gcdL,hi,hj,show Nat.gcd 2 4 = 2 by decide]
    exact pos _ le_rfl (by omega)
end Paired
