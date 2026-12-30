import PrimeExchange
import BoardCost

/- A block score is twice the Delacorte score on the cells of the
   multiples, using the quotients as labels. -/
noncomputable section
namespace PrimeExchange
open Finset DelacorteRadialBound
open scoped Classical
variable {n p q : ℕ}

def block (p : ℕ) (b : Board n) := weighted (portion p) b

def Peers.move (h : Peers (n*n) p q) (b : Board n) : Board n := h.exchange.trans b

theorem Peers.delta (h : Peers (n*n) p q) (b : Board n) :
    2 * (siteScore (h.move b) : ℤ) =
      2 * (siteScore b : ℤ) + ((q:ℤ)-p)*(block p b - block q b) := by
  rw [twice,twice]
  have inner (i : Label n) : h.move b (h.act i) = b i := congrArg b (h.invol i)
  have term (i j : Label n) :
      (Nat.gcd ((h.act i).val+1) ((h.act j).val+1) : ℤ) *
          dst (h.move b (h.act i)) (h.move b (h.act j)) =
        (Nat.gcd (i.val+1) (j.val+1) : ℤ) * dst (b i) (b j) +
          ((q:ℤ)-p)*(portion p (i.val+1) (j.val+1) * dst (b i) (b j) -
            portion q (i.val+1) (j.val+1) * dst (b i) (b j)) := by
    rw [inner,inner,h.num,h.num,h.weight (Nat.succ_pos _) i.isLt (Nat.succ_pos _) j.isLt]
    ring
  let cost (i j : Label n) := (Nat.gcd (i.val+1) (j.val+1) : ℤ) *
    dst (h.move b i) (h.move b j)
  have reidx : raw (h.move b) = ∑ i, ∑ j, cost (h.act i) (h.act j) := by
    change (∑ i, ∑ j, cost i j) = _
    rw [← Equiv.sum_comp h.exchange (fun i => ∑ j, cost i j)]
    exact sum_congr rfl (fun i _ => (Equiv.sum_comp h.exchange (cost (h.act i))).symm)
  rw [reidx]
  simp only [cost,term,sum_add_distrib,← mul_sum,sum_sub_distrib]
  rfl

/-- Ties are ordered by the position of the smallest label of each block. -/
def Ranked (b : Board n) : Prop :=
  ∀ i j : Label n, i < j → Peers (n*n) (i.val+1) (j.val+1) →
    block (i.val+1) b < block (j.val+1) b ∨
    (block (i.val+1) b = block (j.val+1) b ∧ finProdFinEquiv (b i) < finProdFinEquiv (b j))

def Closed (A : Board n → Prop) : Prop :=
  ∀ (b : Board n), A b → ∀ i j : Label n, i < j →
    ∀ h : Peers (n*n) (i.val+1) (j.val+1), A (h.move b)

theorem first_label (i j : Label n) (h : Peers (n*n) (i.val+1) (j.val+1)) :
    h.exchange i = j := by
  have w : 1 ≤ (n*n)/(i.val+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by rw [one_mul]; exact i.isLt)
  have step := (h.pair (Nat.succ_pos 0) w).1
  simp only [Nat.mul_one] at step
  apply Fin.ext
  exact Nat.succ.inj ((h.num i).trans step)

theorem before (i j k : Label n) (lt : k < i)
    (h : Peers (n*n) (i.val+1) (j.val+1)) : h.exchange k = k := by
  have hr : k.val+1 < i.val+1 := Nat.succ_lt_succ lt
  exact h.fixed k (fun d => hr.not_ge (Nat.le_of_dvd (Nat.succ_pos _) d))
    (fun d => (hr.trans h.lt).not_ge (Nat.le_of_dvd (Nat.succ_pos _) d))

theorem best_in_family (A : Board n → Prop) (closed : Closed A)
    (x : Board n) (ok : A x) :
    ∃ b : Board n, A b ∧ Ranked b ∧ siteScore x ≤ siteScore b ∧
      ∀ y : Board n, A y → siteScore y ≤ siteScore b := by
  let f := univ.filter A
  obtain ⟨z,hz,opt⟩ := exists_max_image f siteScore ⟨x,mem_filter.mpr ⟨mem_univ _,ok⟩⟩
  let winners := f.filter (fun b => siteScore b = siteScore z)
  let row (q : Board n) (i : Label n) := finProdFinEquiv (q i)
  obtain ⟨b,hb,least⟩ := exists_min_image winners (fun b => toLex (row b))
    ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨good,eq⟩ := mem_filter.mp hb
  have ab := (mem_filter.mp good).2
  have maximum (y : Board n) (ay : A y) : siteScore y ≤ siteScore b :=
    (opt _ (mem_filter.mpr ⟨mem_univ _,ay⟩)).trans_eq eq.symm
  refine ⟨b,ab,?_,maximum x ok,maximum⟩
  intro i j ij h
  have ay := closed b ab i j ij h
  have bound := maximum _ ay
  have gain := h.delta b
  have pos : 0 < ((j.val+1:ℕ):ℤ) - (i.val+1:ℕ) := by exact sub_pos.mpr (by exact_mod_cast h.lt)
  rcases lt_trichotomy (block (i.val+1) b) (block (j.val+1) b) with low|same|high
  · exact .inl low
  · refine .inr ⟨same,?_⟩
    rw [same,sub_self,mul_zero,add_zero] at gain
    have gy : siteScore (h.move b) = siteScore z := by omega
    have minrow := least (h.move b)
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ay⟩,gy⟩)
    have earlier (k : Label n) (ki : k < i) : row b k = row (h.move b) k := by
      simp only [row,Peers.move,Equiv.trans_apply,before i j k ki h]
    have mi := Pi.apply_le_of_toLex minrow earlier
    simp only [row,Peers.move,Equiv.trans_apply,first_label i j h] at mi
    exact lt_of_le_of_ne mi (finProdFinEquiv.injective.ne (b.injective.ne ij.ne))
  have gt := mul_pos pos (sub_pos.mpr high)
  omega

theorem restricted_iff (A : Board n → Prop) (closed : Closed A) (T : ℕ) :
    (∀ b : Board n, A b → siteScore b ≤ T) ↔
    (∀ b : Board n, A b → Ranked b → siteScore b ≤ T) := by
  constructor
  · exact fun h b f _ => h b f
  intro h x hx
  obtain ⟨b,ab,r,le,_⟩ := best_in_family A closed x hx
  exact le.trans (h b ab r)

theorem upper_iff (n T : ℕ) :
    OMA.S_oeis_a261177.a n ≤ T ↔
    ∀ b : Board n, Ranked b → siteScore b ≤ T := by
  constructor
  · intro h b _
    let σ := b.symm.trans (finProdFinEquiv (m:=n) (n:=n)).symm
    have eq : siteScore b = OMA.S_oeis_a261177.val n
        (fun p => (finProdFinEquiv (σ p)).val+1) := by
      simp only [siteScore,σ,Equiv.trans_apply,Equiv.apply_symm_apply]
    rw [eq]
    exact le_trans (le_sup (f:=fun g : Equiv.Perm (Cell n) =>
      OMA.S_oeis_a261177.val n (fun p => (finProdFinEquiv (g p)).val+1)) (mem_univ σ)) h
  intro h
  apply Finset.sup_le
  intro σ _
  let b := (σ.trans finProdFinEquiv).symm
  change siteScore b ≤ _
  exact (restricted_iff (fun _ => True) (fun _ _ _ _ _ _ => trivial) T).mpr (fun q _ => h q) b trivial

end PrimeExchange
#check PrimeExchange.upper_iff
#print axioms PrimeExchange.Peers.delta
#print axioms PrimeExchange.best_in_family
#print axioms PrimeExchange.restricted_iff
#print axioms PrimeExchange.upper_iff
