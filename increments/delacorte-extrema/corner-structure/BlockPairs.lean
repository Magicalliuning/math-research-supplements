import PrimeOrder
import Profiles

/- Recognizable changes of a single record board need not be
   simultaneous symmetries of the score function. -/
noncomputable section
namespace PrimeExchange
open Finset DelacorteRadialBound
variable {n : ℕ}

def Global (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n)) : Prop :=
  ∀ b : Board n, siteScore ((g.symm.trans b).trans h) = siteScore b

def Rigid (i : Label n) : Prop :=
  ∀ j, Paired.Profile i j → j = i

theorem cast_score (b : Board n) : (siteScore b : ℤ) = GridR1.score b := by
  rw [unordered,Int.toNat_of_nonneg]
  unfold GridR1.score
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split
    · unfold GridR1.weight GridR1.distSq;positivity
    · exact le_rfl

theorem invariant (size : 3 ≤ n) {g : Equiv.Perm (Label n)}
    {h : Equiv.Perm (Cell n)} (c : Global g h) (b : Board n)
    {i j : Label n} (pi : Rigid i) (pj : Rigid j) :
    GridR1.distSq (((g.symm.trans b).trans h) i) (((g.symm.trans b).trans h) j) =
      GridR1.distSq (b i) (b j) := by
  have p : GridR1.Paired g h := by
    intro q
    rw [← cast_score,← cast_score,c q]
  obtain ⟨a,d⟩ := (profile_classification size g h).mp p
  have u : g.symm i = i := g.symm_apply_eq.mpr (pi _ (a i)).symm
  have v : g.symm j = j := g.symm_apply_eq.mpr (pj _ (a j)).symm
  simp only [Equiv.trans_apply,u,v,d _ _]

def Separate {m : ℕ} (f : Fin m → Board n) : Prop :=
  ∀ i j, i ≠ j → ∀ (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n)),
    Global g h → (g.symm.trans (f i)).trans h ≠ f j

theorem certify {m d : ℕ} (size : 3 ≤ n) (f : Fin m → Board n)
    (u v : Fin d → Label n)
    (au : ∀ l, Rigid (u l)) (av : ∀ l, Rigid (v l))
    (test : ∀ i j : Fin m, i ≠ j → ∃ l : Fin d,
      GridR1.distSq (f i (u l)) (f i (v l)) ≠ GridR1.distSq (f j (u l)) (f j (v l))) :
    Separate f := by
  intro i j ne g h global e
  obtain ⟨l,hl⟩ := test i j ne
  have q := invariant size global (f i) (au l) (av l)
  rw [e] at q
  exact hl q.symm

theorem two_terms (b : Board n) (i j : Label n) (p : ℕ)
    (a : i.val+1 = p) (z : j.val+1 = 2*p) (hi : n*n < 3*p) :
    block p b = 2 * dst (b i) (b j) := by
  have pos : 0 < p := by omega
  have ij : i ≠ j := fun h => by rw [h] at a; omega
  have eq : (univ.filter (fun t : Label n => p ∣ t.val+1)) = {i,j} := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨k,hk⟩
      have lt : k < 3 := by
        apply Nat.lt_of_mul_lt_mul_left (a := p)
        rw [← hk];omega
      interval_cases k
      · simp at hk
      · simp only [mul_one] at hk
        exact .inl (Fin.ext (Nat.succ.inj (hk.trans a.symm)))
      · rw [mul_comm p 2] at hk
        exact .inr (Fin.ext (Nat.succ.inj (hk.trans z.symm)))
    rintro (rfl|rfl)
    · rw [a]
    · rw [z];exact dvd_mul_left _ _
  let cost (x y : Label n) := portion p (x.val+1) (y.val+1) * dst (b x) (b y)
  have out (x y : Label n) (h : x ∉ ({i,j} : Finset (Label n))) : cost x y = 0 := by
    simp only [← eq,mem_filter,mem_univ,true_and] at h
    simp [cost,portion,h]
  have out' (x y : Label n) (h : y ∉ ({i,j} : Finset (Label n))) : cost x y = 0 := by
    simp only [← eq,mem_filter,mem_univ,true_and] at h
    simp [cost,portion,h]
  have e : block p b = ∑ x ∈ ({i,j} : Finset (Label n)), ∑ y ∈ ({i,j} : Finset (Label n)),
      cost x y := by
    change (∑ x, ∑ y, cost x y) = _
    calc
      _ = ∑ x ∈ ({i,j} : Finset (Label n)), ∑ y, cost x y :=
        (sum_subset (subset_univ _) (fun x _ hx => sum_eq_zero (fun y _ => out x y hx))).symm
      _ = _ := sum_congr rfl (fun x _ =>
        (sum_subset (subset_univ _) (fun y _ hy => out' x y hy)).symm)
  have k : portion p (i.val+1) (j.val+1) = 1 := by
    rw [portion,a,z,if_pos ⟨dvd_refl _,dvd_mul_left _ _⟩,Nat.div_self pos,
        Nat.mul_div_left _ pos];norm_num
  have t : portion p (j.val+1) (i.val+1) = 1 := by
    rw [portion,a,z,if_pos ⟨dvd_mul_left _ _,dvd_refl _⟩,Nat.div_self pos,
        Nat.mul_div_left _ pos];norm_num
  rw [e]
  simp only [sum_pair ij,cost,k,t,one_mul]
  unfold dst
  ring

theorem equal_pair {p q : ℕ} (h : Peers (n*n) p q)
    (b : Board n) (i j u v : Label n)
    (a : i.val+1 = p) (e : j.val+1 = 2*p) (z : u.val+1 = q) (r : v.val+1 = 2*q)
    (hi : n*n < 3*p)
    (tie : dst (b i) (b j) = dst (b u) (b v)) :
    siteScore (h.move b) = siteScore b := by
  have eq := h.delta b
  rw [two_terms b i j p a e hi,two_terms b u v q z r (by have := h.lt;omega),
    tie,sub_self,mul_zero,add_zero] at eq
  omega

end PrimeExchange
#print axioms PrimeExchange.invariant
#print axioms PrimeExchange.two_terms
#print axioms PrimeExchange.equal_pair
