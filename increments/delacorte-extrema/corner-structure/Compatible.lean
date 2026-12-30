import BlockPrices
/- A compatibility check runs on one group of live primes at a time.
   Equal scores may occur. The inequalities on block values are weak. -/
noncomputable section
namespace PrimeExchange
open Finset DelacorteSparse DelacorteRadialBound
open scoped Classical
variable {n : ℕ}

def printed (i : Live n) : ℕ := i.val.val.val + 1

/-- All multiples of p other than p itself are composite. A prospective
    block score therefore uses just one free location. -/
def candidate (x : Core n → Cells n) (i : Live n) (s : Holes x) : ℤ :=
  let pos := fun k : Label n => if h : composite k then x ⟨k,h⟩ else s.val
  ∑ k : Label n, ∑ l : Label n,
    portion (printed i) (k.val+1) (l.val+1) * dst (pos k) (pos l)

theorem prime (i : Live n) : Nat.Prime (printed i) := by
  rcases not_not.mp i.val.property with one|p
  · exact absurd one (ne_of_gt i.property.1)
  exact p

theorem candidate_at (b : Board n) (i : Live n) :
    candidate (restrict b) i (matched b i.val) = block (printed i) b := by
  let pos := fun k : Label n => if h : composite k then restrict b ⟨k,h⟩ else (matched b i.val).val
  have same (k : Label n) (d : printed i ∣ k.val+1) : pos k = b k := by
    by_cases h : composite k
    · simp only [pos,dif_pos h]; rfl
    have id : printed i = k.val+1 := by
      rcases not_not.mp h with a|a
      · exfalso
        have le := Nat.le_of_dvd (Nat.succ_pos _) d
        have lt := (prime i).one_lt
        omega
      exact (a.eq_one_or_self_of_dvd _ d).resolve_left (prime i).ne_one
    have e : i.val.val = k := Fin.ext (Nat.succ.inj id)
    simp only [pos,dif_neg h]
    change b i.val.val = b k
    rw [e]
  unfold candidate block weighted
  refine sum_congr rfl (fun k _ => sum_congr rfl (fun l _ => ?_))
  change portion (printed i) (k.val+1) (l.val+1) * dst (pos k) (pos l) = _
  by_cases h : printed i ∣ k.val+1 ∧ printed i ∣ l.val+1
  · rw [same k h.1,same l h.2]
  simp only [portion,if_neg h,zero_mul]

def sameCount (i j : Live n) := n*n / printed i = n*n / printed j

/-- This predicate depends only on S and the composite injection.
    The witness g has no constraints outside the single quotient class. -/
def supported (x : Core n → Cells n) (S : Live n → Finset (Holes x))
    (i : Live n) (s : Holes x) :=
  ∃ g : Live n → Holes x, g i = s ∧
    (∀ j, sameCount i j → g j ∈ S j) ∧
    ∀ j k, sameCount i j → sameCount i k → printed j < printed k →
      g j ≠ g k ∧ candidate x j (g j) ≤ candidate x k (g k)

def screen (x : Core n → Cells n) (S : Live n → Finset (Holes x))
    (i : Live n) : Finset (Holes x) := (S i).filter (supported x S i)

def ScreenPrices (T : ℕ) (x : Core n → Cells n) :=
  ∃ S : Live n → Finset (Holes x), Top (activeW live (profit x)) S ∧
    ShortCover (activeW live (profit x)) (screen x S) (budget (fixedPart x) T)

theorem keep_cover {x : Core n → Cells n} {T : ℕ} (h : HasPrices T x) : ScreenPrices T x := by
  obtain ⟨S,t,u,v,cov,nn,lt⟩ := h
  exact ⟨S,t,u,v,fun i j hit => cov i j (mem_filter.mp hit).1,nn,lt⟩

/-- The active injection is extended exactly, including a tie move.
    Locations outside the active set are filled by the unused labels. -/
theorem realize (x : Core n → Cells n) (inj : Function.Injective x)
    (g : Live n → Holes x) (hg : Function.Injective g) :
    ∃ r : Board n, restrict r = x ∧ (∀ i : Live n, r i.val.val = (g i).val) ∧
      ∀ T : ℕ, T < siteScore r ↔
        2*((T:ℤ)+1) ≤ fixedPart x + 2 * ∑ i, activeW live (profit x) i (g i) := by
  obtain ⟨e⟩ := holes_equiv x inj
  obtain ⟨f,hf⟩ := fill live e g hg
  let a := Equiv.ofInjective x inj
  let r := (Equiv.sumCompl composite).symm.trans
    ((Equiv.sumCongr a f).trans (Equiv.sumCompl (fun s => s ∈ Set.range x)))
  have qc : restrict r = x := by
    funext i
    change r i.val = _
    rw [show i.val = Equiv.sumCompl composite (.inl i) from rfl]
    unfold r; rw [Equiv.trans_apply,Equiv.symm_apply_apply]; rfl
  have qp (i : Rest n) : r i.val = (f i).val := by
    rw [show i.val = Equiv.sumCompl composite (.inr i) from rfl]
    unfold r;rw [Equiv.trans_apply,Equiv.symm_apply_apply]; rfl
  refine ⟨r,qc,fun i => (qp i.val).trans (congrArg Subtype.val (hf i)),?_⟩
  intro T
  rw [pair_split]
  have h (i : Rest n) : profit (restrict r) i (matched r i) = profit x i (f i) := by
    change (∑ j : Core n, (W _ _ - 1) * D (r i.val) (restrict r j)) = _
    rw [qc,qp]; rfl
  simp only [h,qc]
  rw [partial_sum live (profit x) f (harmless x)]
  simp only [hf]

theorem weak_order (C : (Core n → Cells n) → Prop)
    (closed : Closed (fun q => C (restrict q))) (r : Board n) (hr : C (restrict r))
    (best : ∀ b : Board n, C (restrict b) → siteScore b ≤ siteScore r)
    (i j : Live n) (count : sameCount i j) (lt : printed i < printed j) :
    block (printed i) r ≤ block (printed j) r := by
  have h : Peers (n*n) (printed i) (printed j) := ⟨prime i,prime j,lt,count⟩
  have ij : i.val.val < j.val.val := Nat.lt_of_succ_lt_succ lt
  have le : siteScore (h.move r) ≤ siteScore r := best _ (closed r hr _ _ ij h)
  have eq := h.delta r
  by_contra! hi
  have pos : (0:ℤ) < (printed j:ℤ) - printed i := sub_pos.mpr (Int.ofNat_lt.mpr lt)
  have gt := mul_pos pos (sub_pos.mpr hi)
  omega

theorem passes (C : (Core n → Cells n) → Prop)
    (closed : Closed (fun q => C (restrict q)))
    (x : Core n → Cells n) (r : Board n) (hr : restrict r = x) (ok : C x)
    (best : ∀ b : Board n, C (restrict b) → siteScore b ≤ siteScore r)
    (S : Live n → Finset (Holes x)) (g : Live n → Holes x)
    (fixed : ∀ i : Live n, r i.val.val = (g i).val) (inside : ∀ i, g i ∈ S i) :
    ∀ i, g i ∈ screen x S i := by
  subst x
  have id (i : Live n) : g i = matched r i.val := Subtype.ext (fixed i).symm
  intro i
  refine mem_filter.mpr ⟨inside i,g,rfl,fun j _ => inside j,?_⟩
  intro j k h1 h2 lt
  have cmp : sameCount j k := Eq.trans (Eq.symm h1) h2
  have ne : j.val.val ≠ k.val.val := by
    intro he
    exact lt.ne (congrArg (fun t : Label n => t.val + 1) he)
  rw [id j,id k,candidate_at,candidate_at]
  exact ⟨fun eq => ne (r.injective (congrArg Subtype.val eq)),weak_order C closed r ok best j k cmp lt⟩

end PrimeExchange
#print axioms PrimeExchange.candidate_at
#print axioms PrimeExchange.realize
#print axioms PrimeExchange.passes
