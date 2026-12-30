import Finite

namespace Words6

/-- Refine each old position to an interval. For right twins, the first
interval is ordered in reverse, all subsequent ones in forward order. -/
def expand (n : ℕ) (x : Col) (u : ℕ) : Col :=
  fun i => (n+1) * x i + if i = 0 then n-u else u

variable {x y : Col} {k n B u v : ℕ}

private theorem between_ranks (a : x u < y v) :
    (n+1)*x u + (n+1) ≤ (n+1)*y v := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ a

private theorem interval (x : Col) (i : ℕ) (hu : u ≤ n) :
    (n+1)*x i ≤ expand n x u i ∧ expand n x u i < (n+1)*x i + (n+1) := by
  unfold expand
  split <;> omega

private theorem strict_expand {i j : ℕ} (hu : u ≤ n) (hv : v ≤ n) (l : x i < y j) :
    expand n x u i < expand n y v j :=
  lt_of_lt_of_le (interval x i hu).2
    (le_trans (between_ranks l) (interval y j hv).1)

theorem Runs.expand (h : Runs k B x) (hu : u ≤ n) :
    Runs k ((n+1)*B) (Words6.expand n x u) := by
  intro i
  have cap : (n+1)*x i.val + (n+1) ≤ (n+1)*B := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (h i).1
  exact ⟨lt_of_lt_of_le (interval x i.val hu).2 cap,
    fun hi => strict_expand hu hu ((h i).2 hi)⟩

theorem Runs.strict (h : Runs k B x) {i j : ℕ} (lt : i < j) (hj : j < k) : x i < x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have xj : x j < x (j+1) := (h ⟨j,by omega⟩).2 hj
    by_cases e : i = j
    · subst i; exact xj
    exact lt_trans (ih (by omega) (by omega)) xj

theorem Apart.expand (a : Apart k x y) (hu : u ≤ n) (hv : v ≤ n) :
    Apart k (Words6.expand n x u) (Words6.expand n y v) := by
  intro i j
  rcases lt_or_gt_of_ne (a i j) with g | g
  · exact ne_of_lt (strict_expand hu hv g)
  exact ne_of_gt (strict_expand hv hu g)

theorem expand_starts (a : Apart k x y) (hu : u ≤ n) (hv : v ≤ n) :
    Starts k (expand n x u) (expand n y v) ↔ Starts k x y := by
  constructor
  · intro h i
    constructor
    · exact (lt_or_gt_of_ne (a i i)).resolve_right
        (fun g => lt_asymm (h i).1 (strict_expand hv hu g))
    intro hi
    exact (lt_or_gt_of_ne (a ⟨i.val+1,hi⟩ i).symm).resolve_right
      (fun g => lt_asymm ((h i).2 hi) (strict_expand hu hv g))
  · exact fun h i => ⟨strict_expand hu hv (h i).1,
      fun hi => strict_expand hv hu ((h i).2 hi)⟩

theorem expand_alt (a : Apart k x y) (hu : u ≤ n) (hv : v ≤ n) :
    Alternates k (expand n x u) (expand n y v) ↔ Alternates k x y :=
  or_congr (expand_starts a hu hv) (expand_starts (fun i j => (a j i).symm) hv hu)

theorem no_twin_start (x : Col) (hk : 2 ≤ k) (hu : u ≤ n) (hv : v ≤ n) :
    ¬ Starts k (expand n x u) (expand n x v) := by
  intro h
  have p : (n+1)*x 0 + (n-u) < (n+1)*x 0 + (n-v) := (h ⟨0,by omega⟩).1
  have q : (n+1)*x 1 + u < (n+1)*x 1 + v := (h ⟨1,by omega⟩).1
  omega

theorem twins_apart (h : Runs k B x) (hu : u ≤ n) (hv : v ≤ n) (ne : u ≠ v) :
    Apart k (expand n x u) (expand n x v) := by
  intro i j
  rcases lt_trichotomy i.val j.val with l|e|l
  · exact ne_of_lt (strict_expand hu hv (h.strict l j.isLt))
  · rw [e]
    unfold expand
    split <;> omega
  exact ne_of_gt (strict_expand hv hu (h.strict l i.isLt))

/-- Restrict and relabel the left side. On the right take any map,
allowing arbitrary deletions and repeated neighbourhoods. -/
theorem Rep.blowup {L R A : Type} {E : L → R → Prop} (H : Rep E k) (hk : 2 ≤ k)
    (f : A → L) (inj : Function.Injective f) (g : Fin n → R) :
    Rep (fun i r => E (f i) (g r)) k := by
  obtain ⟨B,X,Y,hx,hy,h⟩ := H
  have sm : ∀ r : Fin n, r.val ≤ n := fun r => Nat.le_of_lt r.isLt
  have z : 0 ≤ n := Nat.zero_le _
  refine ⟨(n+1)*B,fun i => expand n (X (f i)) 0,fun r => expand n (Y (g r)) r.val,
    ⟨fun i => (hx.1 _).expand z,?_⟩,⟨fun r => (hy.1 _).expand (sm r),?_⟩,?_⟩
  · intro i j ne
    obtain ⟨a,b⟩ := hx.2 (f i) (f j) (fun e => ne (inj e))
    exact ⟨a.expand z z,fun l => b ((expand_alt a z z).mp l)⟩
  · intro i j ne
    by_cases eq : g i = g j
    · dsimp only
      rw [eq]
      exact ⟨twins_apart (hy.1 _) (sm i) (sm j) (fun hv => ne (Fin.ext hv)),
        fun l => l.elim (no_twin_start _ hk (sm i) (sm j)) (no_twin_start _ hk (sm j) (sm i))⟩
    obtain ⟨a,b⟩ := hy.2 (g i) (g j) eq
    exact ⟨a.expand (sm i) (sm j),fun l => b ((expand_alt a (sm i) (sm j)).mp l)⟩
  · intro i r
    obtain ⟨a,b⟩ := h (f i) (g r)
    exact ⟨a.expand z (sm r),b.trans (expand_alt a z (sm r)).symm⟩

#print axioms Rep.blowup
end Words6
