import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution

/-! A direct decomposition of the naturals gives an exact mixed-representation count
after thickening one side by translates taken from the other. -/

open Finset AdditiveCombinatorics
open scoped Classical

namespace Erdos66DigitLayers

def Valid (S T : Set ℕ) (n : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + p.2 = n

def Direct (S T : Set ℕ) : Prop := ∀ n, ∃! p, Valid S T n p

/-- Nonzero digits may occur only at positions in `P`, starting at position `i`. -/
inductive Digits (q : ℕ) (P : Set ℕ) : ℕ → ℕ → Prop where
  | zero (i) : Digits q P i 0
  | push {i r a} (hr : r < q) (hp : r ≠ 0 → i ∈ P) (ha : Digits q P (i+1) a) :
      Digits q P i (r+q*a)

def digitSet (q : ℕ) (P : Set ℕ) (i : ℕ) : Set ℕ := {a | Digits q P i a}

private theorem peel {q i x : ℕ} {P : Set ℕ} (hq : 0 < q) (hx : Digits q P i x) :
    Digits q P (i+1) (x/q) ∧ (x%q ≠ 0 → i ∈ P) := by
  cases hx with
  | zero i => simp [Digits.zero]
  | push hr hp ha =>
    simpa only [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] using
        (show _ ∧ _ from ⟨ha,hp⟩)

private theorem tail_valid {q i n x y : ℕ} {P : Set ℕ} (hq : 0 < q)
    (hx : Digits q P i x) (hy : Digits q Pᶜ i y) (hs : x+y=n) :
    Valid (digitSet q P (i+1)) (digitSet q Pᶜ (i+1)) (n/q) (x/q,y/q) ∧
      x%q = (if i ∈ P then n%q else 0) ∧ y%q = (if i ∈ P then 0 else n%q) := by
  classical
  obtain ⟨hx',hu⟩ := peel hq hx
  obtain ⟨hy',hv⟩ := peel hq hy
  have hxy : n = (x%q+y%q) + q*(x/q+y/q) := by
    rw [Nat.mul_add]
    have := Nat.mod_add_div x q
    have := Nat.mod_add_div y q
    omega
  have hrem : x%q+y%q < q := by
    by_cases hp : i ∈ P
    · have hh : y%q=0 := by by_contra h; exact hv h hp
      simpa [hh] using Nat.mod_lt x hq
    · have hh : x%q=0 := by by_contra h; exact hp (hu h)
      simpa [hh] using Nat.mod_lt y hq
  have hd : n/q=x/q+y/q := by
    rw [hxy, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hrem, Nat.zero_add]
  have hm : n%q=x%q+y%q := by
    rw [hxy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
  refine ⟨⟨hx',hy',hd.symm⟩,?_⟩
  by_cases hp : i ∈ P
  · have hh : y%q=0 := by by_contra h; exact hv h hp
    simp [hp,hm,hh]
  · have hh : x%q=0 := by by_contra h; exact hp (hu h)
    simp [hp,hm,hh]

/-- A partition of the base-`q` digit positions yields an exact direct sum on all naturals. -/
theorem digit_direct {q : ℕ} (hq : 1 < q) (P : Set ℕ) (i : ℕ) :
    Direct (digitSet q P i) (digitSet q Pᶜ i) := by
  classical
  intro n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hz : n=0
    · subst n
      refine ⟨(0,0),⟨Digits.zero _,Digits.zero _,rfl⟩,?_⟩
      rintro ⟨x,y⟩ ⟨_,_,hs⟩
      change x+y=0 at hs
      obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hs
      rfl
    have hpos : 0 < q := by omega
    obtain ⟨⟨s,t⟩,⟨hs,ht,hst⟩,unique⟩ := ih (n/q) (Nat.div_lt_self (by omega) hq) (i+1)
    change s+t=n/q at hst
    let l := if i ∈ P then n%q else 0
    let r := if i ∈ P then 0 else n%q
    have hl : l<q := by dsimp [l]; split <;> first | exact Nat.mod_lt _ hpos | exact hpos
    have hr : r<q := by dsimp [r]; split <;> first | exact Nat.mod_lt _ hpos | exact hpos
    have hsum : l+r=n%q := by dsimp [l,r]; split <;> simp
    have hlp : l≠0 → i∈P := by dsimp [l]; split <;> simp_all
    have hrp : r≠0 → i∈Pᶜ := by dsimp [r]; split <;> simp_all
    refine ⟨(l+q*s,r+q*t),⟨Digits.push hl hlp hs,Digits.push hr hrp ht,?_⟩,?_⟩
    · change l+q*s+(r+q*t)=n
      have hn := Nat.mod_add_div n q
      rw [← hst,Nat.mul_add] at hn
      omega
    · rintro ⟨x,y⟩ ⟨hx,hy,he⟩
      obtain ⟨hvt,hxl,hyr⟩ := tail_valid hpos hx hy he
      obtain ⟨hxs,hyt⟩ := Prod.ext_iff.mp (unique _ hvt)
      change x/q=s at hxs
      change y/q=t at hyt
      change x%q=l at hxl
      change y%q=r at hyr
      apply Prod.ext
      · simpa only [← hxs,← hxl] using (Nat.mod_add_div x q).symm
      · simpa only [← hyt,← hyr] using (Nat.mod_add_div y q).symm

def layers (S U : Set ℕ) : Set ℕ := {x | ∃ s ∈ S, ∃ u ∈ U, s+u=x}

noncomputable def pairs (S T : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal n).filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ T

private theorem self (S : Set ℕ) (n : ℕ) : sumRep S n = (pairs S S n).card :=
  sumRep_def S n

private theorem mem_pairs {S T : Set ℕ} {x y n : ℕ} :
    (x,y) ∈ pairs S T n ↔ Valid S T n (x,y) := by
  simp only [pairs, Finset.mem_filter, Finset.mem_antidiagonal, Valid]
  tauto

private theorem unique_pair {S T : Set ℕ} (h : Direct S T) {n : ℕ} {p q : ℕ × ℕ}
    (hp : Valid S T n p) (hq : Valid S T n q) : p=q :=
  (h n).unique hp hq

theorem layer_inter {S T U : Set ℕ} (h : Direct S T) (hu : U ⊆ T) (h0 : 0 ∈ S) :
    layers S U ∩ T = U := by
  ext x
  constructor
  · rintro ⟨⟨s, hs, u, hU, he⟩, hT⟩
    have hp := unique_pair h (p := (s,u)) (q := (0,x)) (n := x)
      ⟨hs,hu hU,he⟩ ⟨h0,hT,Nat.zero_add x⟩
    have hx : u = x := congrArg Prod.snd hp
    exact hx ▸ hU
  · intro hx
    exact ⟨⟨0,h0,x,hx,Nat.zero_add x⟩,hu hx⟩

/-- Recovering the translation label suffices, even for labels outside `T`. -/
theorem mixed_tagged {S T U : Set ℕ} (h : Direct S T)
    (tag : ∀ s ∈ S, ∀ t ∈ S, ∀ u ∈ U, ∀ v ∈ U, s+u=t+v → u=v) (n : ℕ) :
    (pairs (layers S U) T n).card = ((Finset.range (n+1)).filter (· ∈ U)).card := by
  classical
  let d (v : ℕ) := Classical.choose (h v)
  have hd (v : ℕ) : Valid S T v (d v) := (Classical.choose_spec (h v)).1
  let points := (Finset.range (n+1)).filter (· ∈ U)
  let move (u : ℕ) : ℕ × ℕ := ((d (n-u)).1 + u, (d (n-u)).2)
  have image_eq : points.image move = pairs (layers S U) T n := by
    ext ⟨x,y⟩
    constructor
    · intro hp
      obtain ⟨u, hum, huv⟩ := Finset.mem_image.mp hp
      obtain ⟨hr,hu'⟩ := Finset.mem_filter.mp hum
      have hb := Finset.mem_range.mp hr
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp huv
      obtain ⟨hs,ht,he⟩ := hd (n-u)
      apply mem_pairs.mpr
      refine ⟨⟨_,hs,u,hu',rfl⟩,ht,?_⟩
      change (d (n-u)).1 + u + (d (n-u)).2 = n
      omega
    · intro hp
      obtain ⟨⟨s,hs,u,hu',he⟩,hy,ht⟩ := mem_pairs.mp hp
      change x + y = n at ht
      have hv : Valid S T (n-u) (s,y) := ⟨hs,hy,by change s+y=n-u; omega⟩
      have heq := unique_pair h (hd (n-u)) hv
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),hu'⟩,by simp [move,heq,he]⟩
  have hin : Set.InjOn move (↑points) := by
    intro u hup v hvp he
    have hs := congrArg Prod.fst he
    change (d (n-u)).1+u=(d (n-v)).1+v at hs
    exact tag _ (hd _).1 _ (hd _).1 _ (Finset.mem_filter.mp hup).2 _
      (Finset.mem_filter.mp hvp).2 hs
  rw [← image_eq, Finset.card_image_iff.mpr hin]

/-- Labels chosen from the complementary set can be recovered by direct decomposition. -/
theorem mixed_layers {S T U : Set ℕ} (h : Direct S T) (hu : U ⊆ T) (n : ℕ) :
    (pairs (layers S U) T n).card = ((Finset.range (n+1)).filter (· ∈ U)).card := by
  apply mixed_tagged h _ n
  intro s hs t ht u hum v hvm he
  exact congrArg Prod.snd (unique_pair h (p := (s,u)) (q := (t,v)) (n := t+v)
    ⟨hs,hu hum,he⟩ ⟨ht,hu hvm,rfl⟩)

private theorem swap_count (S T : Set ℕ) (n : ℕ) :
    (pairs S T n).card = (pairs T S n).card := by
  have he : (pairs S T n).image Prod.swap = pairs T S n := by
    ext ⟨x,y⟩
    constructor
    · intro hp
      obtain ⟨⟨a,b⟩,hab,heq⟩ := Finset.mem_image.mp hp
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp heq
      obtain ⟨ha,hb,hs⟩ := mem_pairs.mp hab
      exact mem_pairs.mpr ⟨hb,ha,by change b+a=n; simpa [Nat.add_comm] using hs⟩
    · intro hp
      obtain ⟨hx,hy,hs⟩ := mem_pairs.mp hp
      exact Finset.mem_image.mpr ⟨(y,x),mem_pairs.mpr
        ⟨hy,hx,by change y+x=n; simpa [Nat.add_comm] using hs⟩,rfl⟩
  rw [← he, Finset.card_image_of_injective _ Prod.swap_injective]

/-- The only double count between the two directions has both endpoints in the intersection. -/
theorem union_lower (L T : Set ℕ) (n : ℕ) :
    2 * (pairs L T n).card ≤ sumRep (L∪T) n + sumRep (L∩T) n := by
  classical
  have sub : pairs L T n ∪ pairs T L n ⊆ pairs (L∪T) (L∪T) n := by
    rintro ⟨x,y⟩ hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨hx,hy,he⟩ := mem_pairs.mp h
      exact mem_pairs.mpr ⟨Or.inl hx,Or.inr hy,he⟩
    · obtain ⟨hx,hy,he⟩ := mem_pairs.mp h
      exact mem_pairs.mpr ⟨Or.inr hx,Or.inl hy,he⟩
  have inter : pairs L T n ∩ pairs T L n = pairs (L∩T) (L∩T) n := by
    ext ⟨x,y⟩
    simp only [Finset.mem_inter, mem_pairs, Valid, Set.mem_inter_iff]
    tauto
  have cnt := Finset.card_union_add_card_inter (pairs L T n) (pairs T L n)
  rw [inter, ← swap_count L T n] at cnt
  have le := Finset.card_le_card sub
  simp only [self]
  omega

/-- Outside both self-sum supports there are exactly two orientations per mixed pair. -/
theorem union_off_support (L T : Set ℕ) (n : ℕ) (hl : sumRep L n = 0) (ht : sumRep T n = 0) :
    sumRep (L∪T) n = 2 * (pairs L T n).card := by
  classical
  have emptyL : pairs L L n = ∅ := Finset.card_eq_zero.mp ((self L n).symm.trans hl)
  have emptyT : pairs T T n = ∅ := Finset.card_eq_zero.mp ((self T n).symm.trans ht)
  have exclude {D : Set ℕ} (h : pairs D D n = ∅) {x y : ℕ}
      (hx : x ∈ D) (hy : y ∈ D) (hs : x+y=n) : False := by
    have hh : (x,y) ∈ pairs D D n := mem_pairs.mpr ⟨hx,hy,hs⟩
    rw [h] at hh
    exact Finset.notMem_empty _ hh
  have he : pairs (L∪T) (L∪T) n = pairs L T n ∪ pairs T L n := by
    ext ⟨x,y⟩
    simp only [Finset.mem_union, mem_pairs, Valid, Set.mem_union]
    constructor
    · rintro ⟨hx,hy,hs⟩
      rcases hx with h | h <;> rcases hy with k | k
      · exact (exclude emptyL h k hs).elim
      · exact Or.inl ⟨h,k,hs⟩
      · exact Or.inr ⟨h,k,hs⟩
      · exact (exclude emptyT h k hs).elim
    · rintro (⟨hx,hy,hs⟩|⟨hx,hy,hs⟩)
      · exact ⟨Or.inl hx,Or.inr hy,hs⟩
      · exact ⟨Or.inr hx,Or.inl hy,hs⟩
  have dis : Disjoint (pairs L T n) (pairs T L n) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h1 h2
    obtain ⟨hx,_,hs⟩ := mem_pairs.mp h1
    exact exclude emptyL hx (mem_pairs.mp h2).2.1 hs
  rw [self, he, Finset.card_union_of_disjoint dis, ← swap_count L T n, two_mul]

/-- Both estimates for the same set. The error in the global lower bound is exactly
controlled by the intersection, including diagonal representations. -/
theorem tagged_union {S T U : Set ℕ} (h : Direct S T)
    (tag : ∀ s ∈ S, ∀ t ∈ S, ∀ u ∈ U, ∀ v ∈ U, s+u=t+v → u=v) (n : ℕ) :
    let L := layers S U
    let target := 2 * ((Finset.range (n+1)).filter (· ∈ U)).card
    target ≤ sumRep (L∪T) n + sumRep (L∩T) n ∧
      (sumRep L n = 0 → sumRep T n = 0 → sumRep (L∪T) n = target) := by
  dsimp only
  rw [← mixed_tagged h tag n]
  exact ⟨union_lower _ _ _, union_off_support _ _ _⟩

private def value (q m : ℕ) (d : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range m, d i * q^i

private theorem value_lt {q : ℕ} (m : ℕ) (d : ℕ → ℕ) (hd : ∀ i, d i < q) :
    value q m d < q^m := by
  induction m with
  | zero => simp [value]
  | succ m ih =>
    unfold value at *
    rw [Finset.sum_range_succ, pow_succ']
    calc
      _ < q^m + d m * q^m := Nat.add_lt_add_right ih _
      _ = (d m + 1) * q^m := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (hd m)

private theorem value_inj {q : ℕ} (hq : 0 < q) (m : ℕ) (d f : ℕ → ℕ)
    (hd : ∀ i, d i < q) (hf : ∀ i, f i < q) (he : value q m d = value q m f) :
    ∀ i < m, d i = f i := by
  induction m with
  | zero => omega
  | succ m ih =>
    have he' : value q m d + q^m * d m = value q m f + q^m * f m := by
      simpa only [value,Finset.sum_range_succ,Nat.mul_comm (d m),Nat.mul_comm (f m)] using he
    have high := congrArg (fun x ↦ x / q^m) he'
    simp only [Nat.add_mul_div_left _ _ (Nat.pow_pos hq), Nat.div_eq_of_lt (value_lt m d hd),
      Nat.div_eq_of_lt (value_lt m f hf), Nat.zero_add] at high
    rw [high] at he'
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact ih (Nat.add_right_cancel he') i h
    · exact high

private def bit (F : Finset ℕ) (i : ℕ) : ℕ := if i ∈ F then 1 else 0

private theorem pair_value (q m : ℕ) (F G : Finset ℕ) :
    value q m (fun i ↦ bit F i + bit G i) = value q m (bit F) + value q m (bit G) := by
  simp only [value,Nat.add_mul,Finset.sum_add_distrib]

/-- Values with at most `k` nonzero base-`q` digits, all equal to one. -/
def sparseValues (q m k : ℕ) : Finset ℕ :=
  (((Finset.range m).powerset.filter (fun F ↦ F.card ≤ k)).image (fun F ↦ value q m (bit F)))

/-- At base at least three, two such endpoints can use at most `2*k` positions,
and a fixed target determines those positions without carries. -/
theorem sparse_cap {q : ℕ} (hq : 3 ≤ q) (m k n : ℕ) :
    sumRep (↑(sparseValues q m k) : Set ℕ) n ≤ 2^(2*k) := by
  classical
  let S : Set ℕ := ↑(sparseValues q m k)
  have decode {x : ℕ} (hx : x ∈ S) :
      ∃ F ⊆ Finset.range m, F.card ≤ k ∧ value q m (bit F) = x := by
    obtain ⟨F,hF,he⟩ := Finset.mem_image.mp hx
    obtain ⟨hsub,hcard⟩ := Finset.mem_filter.mp hF
    exact ⟨F, Finset.mem_powerset.mp hsub,hcard,he⟩
  rw [self]
  change (pairs S S n).card ≤ _
  by_cases h : (pairs S S n).Nonempty
  · obtain ⟨⟨a,b⟩,hab⟩ := h
    obtain ⟨ha,hb,he⟩ := mem_pairs.mp hab
    obtain ⟨F,_,hF,rfl⟩ := decode ha
    obtain ⟨G,_,hG,rfl⟩ := decode hb
    let endpoint (W : Finset ℕ) := (value q m (bit W),n - value q m (bit W))
    have bound (K J : Finset ℕ) (i : ℕ) : bit K i + bit J i < q := by
      unfold bit
      split <;> split <;> omega
    have sub : pairs S S n ⊆ (F∪G).powerset.image endpoint := by
      rintro ⟨x,y⟩ hxy
      obtain ⟨hx,hy,hs⟩ := mem_pairs.mp hxy
      obtain ⟨K,hK,_,rfl⟩ := decode hx
      obtain ⟨J,_,_,rfl⟩ := decode hy
      have eqv : value q m (fun i ↦ bit K i + bit J i) = value q m (fun i ↦ bit F i + bit G i) := by
        rw [pair_value,pair_value]
        exact hs.trans he.symm
      have incl : K ⊆ F∪G := by
        intro i hi
        have hi' := value_inj (by omega) m _ _ (bound K J) (bound F G) eqv i (Finset.mem_range.mp (hK hi))
        by_contra ho
        have hno := Finset.notMem_union.mp ho
        simp [bit,hi,hno.1,hno.2] at hi'
      refine Finset.mem_image.mpr ⟨K,Finset.mem_powerset.mpr incl,?_⟩
      apply Prod.ext
      · rfl
      · change n - value q m (bit K) = value q m (bit J)
        change value q m (bit K) + value q m (bit J) = n at hs
        omega
    calc
      _ ≤ ((F∪G).powerset.image endpoint).card := Finset.card_le_card sub
      _ ≤ (F∪G).powerset.card := Finset.card_image_le
      _ = _ := Finset.card_powerset _
      _ ≤ 2^(2*k) := by
        apply Nat.pow_le_pow_right (by decide)
        have := Finset.card_union_le F G
        omega
  · simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.zero_le]

end Erdos66DigitLayers
