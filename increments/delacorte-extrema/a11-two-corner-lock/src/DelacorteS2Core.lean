/-!
# Zero-Mathlib Parametric Stage-1/Stage-2 Certificate Core for Arbitrary Side Length `n`

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

Pure `Init` (zero Mathlib import) parametric checker supporting arbitrary `n ≥ 1` (both odd and even `n`):
- Stage-1 1D prefix-potential bands with per-label forbid masks and reduced-cost domain pruning (`domMs`)
- Stage-2 mixed bands: `BandAny.b0` (all pinned), `BandAny.b1` (1D prefix-potential),
  `BandAny.b2` (exact 2D pair table), `BandAny.b3` (exact 2D prefix-sum DP table)

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace DelacorteS2Any

/-! ## Basic Pure-Init List & Sum Helpers -/

def nthD {α : Type} (xs : List α) (i : Nat) (dflt : α) : α :=
  match xs, i with
  | [], _ => dflt
  | a :: _, 0 => a
  | _ :: as, k + 1 => nthD as k dflt

def sumFN (f : Nat → Int) : List Nat → Int
  | [] => 0
  | x :: xs => f x + sumFN f xs

def sumI : List Int → Int
  | [] => 0
  | x :: xs => x + sumI xs

def sumElem {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumElem f xs

theorem sumFN_cons (f : Nat → Int) (x : Nat) (xs : List Nat) :
    sumFN f (x :: xs) = f x + sumFN f xs := rfl

theorem sumFN_append (f : Nat → Int) (xs ys : List Nat) :
    sumFN f (xs ++ ys) = sumFN f xs + sumFN f ys := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih]; omega

theorem sumFN_add (f g : Nat → Int) (xs : List Nat) :
    sumFN (fun x => f x + g x) xs = sumFN f xs + sumFN g xs := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih]; omega

theorem sumFN_sub (f g : Nat → Int) (xs : List Nat) :
    sumFN (fun x => f x - g x) xs = sumFN f xs - sumFN g xs := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih]; omega

theorem sumFN_mul_left (c : Int) (f : Nat → Int) (xs : List Nat) :
    sumFN (fun x => c * f x) xs = c * sumFN f xs := by
  induction xs with
  | nil => simp [sumFN]
  | cons a as ih => simp [sumFN, ih, Int.mul_add]

theorem sumFN_zero (xs : List Nat) : sumFN (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons _ as ih => simp [sumFN, ih]

theorem sumFN_congr {f g : Nat → Int} {xs : List Nat}
    (h : ∀ x, x ∈ xs → f x = g x) : sumFN f xs = sumFN g xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sumFN]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumFN_le_sumFN {f g : Nat → Int} {xs : List Nat}
    (h : ∀ x, x ∈ xs → f x ≤ g x) : sumFN f xs ≤ sumFN g xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    simp only [sumFN]
    have ha := h a (List.Mem.head _)
    have has := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega

theorem sumFN_nonneg {f : Nat → Int} {xs : List Nat}
    (h : ∀ x, x ∈ xs → 0 ≤ f x) : 0 ≤ sumFN f xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    simp only [sumFN]
    have ha := h a (List.Mem.head _)
    have has := ih (fun x hx => h x (List.Mem.tail _ hx))
    omega

theorem sumFN_swap (f : Nat → Nat → Int) (xs ys : List Nat) :
    sumFN (fun x => sumFN (fun y => f x y) ys) xs =
    sumFN (fun y => sumFN (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    simp only [sumFN]
    induction ys with
    | nil => rfl
    | cons _ _ ihy => simp only [sumFN, ← ihy]; rfl
  | cons a as ih =>
    simp only [sumFN]
    rw [ih, ← sumFN_add]

theorem sumI_eq_sumFN (xs : List Int) :
    sumI xs = sumFN (fun i => nthD xs i 0) (List.range xs.length) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [sumI, List.length_cons]
    rw [List.range_succ_eq_map, sumFN_cons]
    have hmap : ∀ (l : List Nat),
        sumFN (fun i => nthD (a :: as) i 0) (l.map (· + 1)) =
        sumFN (fun i => nthD as i 0) l := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ihk => simp only [List.map_cons, sumFN, nthD, ihk]
    rw [hmap, ← ih]; rfl

theorem sumFN_eq_sumElem (f : Nat → Int) (xs : List Nat) :
    sumFN f xs = sumElem f xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [sumFN, sumElem, ih]

theorem all_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.all p = true) (hx : x ∈ xs) : p x = true := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hx with
    | head => exact h.1
    | tail _ htl => exact ih h.2 htl

theorem mem_nthD {α : Type} (xs : List α) (i : Nat) (dflt : α) (hi : i < xs.length) :
    nthD xs i dflt ∈ xs := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => exact List.Mem.head _
    | succ k => exact List.Mem.tail _ (ih k (Nat.lt_of_succ_lt_succ hi))

theorem nthD_out_of_bounds {α : Type} (xs : List α) (i : Nat) (dflt : α) (hi : xs.length ≤ i) :
    nthD xs i dflt = dflt := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons _ _ ih =>
    cases i with
    | zero => simp at hi
    | succ m => exact ih m (by simp at hi; omega)

def isNodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && isNodupB xs

theorem contains_eq_true_iff (xs : List Nat) (x : Nat) :
    xs.contains x = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by rw [List.contains_nil] at h; cases h), (fun h => by cases h)⟩
  | cons a as ih =>
    rw [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mp h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr h)

theorem isNodupB_sound {xs : List Nat} (h : isNodupB xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    simp only [isNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    have := (contains_eq_true_iff as a).mpr hmem
    rw [h.1] at this; cases this

theorem sumFN_sublist_le {f : Nat → Int} {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ x, x ∈ xs → x ∈ ys)
    (hnn : ∀ y, y ∈ ys → 0 ≤ f y) :
    sumFN f xs ≤ sumFN f ys := by
  induction xs generalizing ys with
  | nil => exact sumFN_nonneg hnn
  | cons a as ih =>
    have hnd_a := List.nodup_cons.mp hnd
    have ha_in : a ∈ ys := hsub a (List.Mem.head _)
    have hsplit : ∀ (zs : List Nat), a ∈ zs →
        ∃ rest, (∀ y, y ∈ rest → y ∈ zs) ∧ (∀ y, y ∈ zs → y = a ∨ y ∈ rest) ∧
        sumFN f zs = f a + sumFN f rest := by
      intro zs hmem
      induction zs with
      | nil => cases hmem
      | cons z zs ihz =>
        cases hmem with
        | head =>
          exact ⟨zs, fun _ hy => List.Mem.tail _ hy, fun _ hy => by
            cases hy with | head => exact Or.inl rfl | tail _ h => exact Or.inr h, rfl⟩
        | tail _ htl =>
          obtain ⟨rest, hsub_r, hcov_r, hsum_r⟩ := ihz htl
          refine ⟨z :: rest, ?_, ?_, ?_⟩
          · intro y hy
            cases hy with
            | head => exact List.Mem.head _
            | tail _ h => exact List.Mem.tail _ (hsub_r y h)
          · intro y hy
            cases hy with
            | head => exact Or.inr (List.Mem.head _)
            | tail _ h =>
              rcases hcov_r y h with rfl | hr
              · exact Or.inl rfl
              · exact Or.inr (List.Mem.tail _ hr)
          · simp only [sumFN, hsum_r]; omega
    obtain ⟨rest, hsub_r, hcov_r, hsum_r⟩ := hsplit ys ha_in
    rw [sumFN_cons, hsum_r]
    have hsub_as : ∀ x, x ∈ as → x ∈ rest := by
      intro x hx
      rcases hcov_r x (hsub x (List.Mem.tail _ hx)) with rfl | hr
      · exact absurd hx hnd_a.1
      · exact hr
    have hih := ih hnd_a.2 hsub_as (fun y hy => hnn y (hsub_r y hy))
    omega

theorem sumFN_eq_of_nodup_same {f : Nat → Int} {xs ys : List Nat}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) :
    sumFN f xs = sumFN f ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b _ => cases (hiff b).mpr (List.Mem.head _)
  | cons a as ih =>
    have hxa := List.nodup_cons.mp hx
    have ha_in : a ∈ ys := (hiff a).mp (List.Mem.head _)
    have hsplit : ∀ (zs : List Nat), zs.Nodup → a ∈ zs →
        ∃ rest, rest.Nodup ∧ a ∉ rest ∧ (∀ y, y ∈ zs ↔ y = a ∨ y ∈ rest) ∧
        sumFN f zs = f a + sumFN f rest := by
      intro zs hndz hmem
      induction zs with
      | nil => cases hmem
      | cons z zs ihz =>
        have hza := List.nodup_cons.mp hndz
        cases hmem with
        | head =>
          exact ⟨zs, hza.2, hza.1, fun y => List.mem_cons, rfl⟩
        | tail _ htl =>
          have hza_ne : z ≠ a := fun heq => hza.1 (heq ▸ htl)
          obtain ⟨rest, hndr, hanr, hcov, hsum⟩ := ihz hza.2 htl
          refine ⟨z :: rest, List.nodup_cons.mpr ⟨?_, hndr⟩, ?_, ?_, ?_⟩
          · intro hz; exact hza.1 ((hcov z).mpr (Or.inr hz))
          · intro ha
            cases ha with
            | head => exact hza_ne rfl
            | tail _ hr => exact hanr hr
          · intro y
            constructor
            · intro hy
              cases hy with
              | head => exact Or.inr (List.Mem.head _)
              | tail _ hy' =>
                rcases (hcov y).mp hy' with rfl | hr
                · exact Or.inl rfl
                · exact Or.inr (List.Mem.tail _ hr)
            · rintro (rfl | hy)
              · exact List.Mem.tail _ htl
              · cases hy with
                | head => exact List.Mem.head _
                | tail _ hr => exact List.Mem.tail _ ((hcov y).mpr (Or.inr hr))
          · simp only [sumFN, hsum]; omega
    obtain ⟨rest, hndr, hanr, hcov, hsum⟩ := hsplit ys hy ha_in
    rw [sumFN_cons, hsum]
    have hiff' : ∀ x, x ∈ as ↔ x ∈ rest := by
      intro x
      constructor
      · intro hxm
        have hne : x ≠ a := fun heq => hxa.1 (heq ▸ hxm)
        rcases (hcov x).mp ((hiff x).mp (List.Mem.tail _ hxm)) with rfl | hr
        · exact absurd rfl hne
        · exact hr
      · intro hxr
        have hne : x ≠ a := fun heq => hanr (heq ▸ hxr)
        rcases List.mem_cons.mp ((hiff x).mpr ((hcov x).mpr (Or.inr hxr))) with rfl | ha'
        · exact absurd rfl hne
        · exact ha'
    rw [ih hxa.2 hndr hiff']

theorem remove_mem {a : Nat} {ys : List Nat} (h : a ∈ ys) :
    ∃ rs : List Nat, rs.length + 1 = ys.length ∧ ∀ x, x ∈ ys → x = a ∨ x ∈ rs := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head =>
      exact ⟨ys, rfl, fun x hx => by
        cases hx with | head => exact Or.inl rfl | tail _ ht => exact Or.inr ht⟩
    | tail _ ht =>
      obtain ⟨rs, hlen, hcov⟩ := ih ht
      refine ⟨y :: rs, by simp; omega, fun x hx => ?_⟩
      cases hx with
      | head => exact Or.inr (List.Mem.head _)
      | tail _ hxt =>
        rcases hcov x hxt with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr (List.Mem.tail _ hr)

theorem length_le_of_nodup_sub {us vs : List Nat}
    (hu : us.Nodup) (hs : ∀ x, x ∈ us → x ∈ vs) : us.length ≤ vs.length := by
  induction us generalizing vs with
  | nil => exact Nat.zero_le _
  | cons u us ihu =>
    have hua := List.nodup_cons.mp hu
    obtain ⟨rs, hrl, hrc⟩ := remove_mem (hs u (List.Mem.head _))
    have hs' : ∀ x, x ∈ us → x ∈ rs := by
      intro x hx'
      rcases hrc x (hs x (List.Mem.tail _ hx')) with rfl | hr
      · exact absurd hx' hua.1
      · exact hr
    have := ihu hua.2 hs'
    simp; omega

theorem sumFN_nodup_subset_eq {f : Nat → Int} {xs ys : List Nat}
    (hx : xs.Nodup) (hy : ys.Nodup) (hlen : xs.length = ys.length)
    (hsub : ∀ a, a ∈ xs → a ∈ ys) : sumFN f xs = sumFN f ys := by
  have hiff : ∀ a, a ∈ xs ↔ a ∈ ys := by
    intro a
    refine ⟨hsub a, fun ha => ?_⟩
    by_cases hax : a ∈ xs
    · exact hax
    · exfalso
      obtain ⟨rs, hrl, hrc⟩ := remove_mem ha
      have hsr : ∀ x, x ∈ xs → x ∈ rs := by
        intro x hx'
        rcases hrc x (hsub x hx') with rfl | hr
        · exact absurd hx' hax
        · exact hr
      have := length_le_of_nodup_sub hx hsr
      omega
  exact sumFN_eq_of_nodup_same hx hy hiff

theorem nodup_map_on {xs : List Nat} {q : Nat → Nat}
    (hinj : ∀ a b, a ∈ xs → b ∈ xs → q a = q b → a = b) (hnd : xs.Nodup) :
    (xs.map q).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    have ha := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih (fun x y hx hy he =>
      hinj x y (List.Mem.tail _ hx) (List.Mem.tail _ hy) he) ha.2⟩
    intro hmem
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hmem
    have := hinj b a (List.Mem.tail _ hb) (List.Mem.head _) heq
    exact ha.1 (this ▸ hb)

theorem sumFN_bij {q qinv : Nat → Nat} {f : Nat → Int} {m : Nat}
    (hq : ∀ i, i < m → q i < m)
    (hli : ∀ i, i < m → qinv (q i) = i) :
    sumFN (fun i => f (q i)) (List.range m) = sumFN f (List.range m) := by
  have hmap : ∀ (l : List Nat),
      sumFN (fun i => f (q i)) l = sumFN f (l.map q) := by
    intro l; induction l with | nil => rfl | cons a as ih => simp [sumFN, ih]
  rw [hmap]
  apply sumFN_nodup_subset_eq
  · exact nodup_map_on (fun a b ha hb heq => by
      have ha' := List.mem_range.mp ha
      have hb' := List.mem_range.mp hb
      have := congrArg qinv heq
      rwa [hli a ha', hli b hb'] at this) List.nodup_range
  · exact List.nodup_range
  · simp
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact List.mem_range.mpr (hq i (List.mem_range.mp hi))

theorem sumFN_ite_eq {m : Nat} (k : Nat) (hk : k < m) (f : Nat → Int) :
    sumFN (fun i => if i == k then f i else 0) (List.range m) = f k := by
  have hsplit : ∀ (xs : List Nat), xs.Nodup →
      sumFN (fun i => if i == k then f i else 0) xs = if k ∈ xs then f k else 0 := by
    intro xs hnd
    induction xs with
    | nil => simp [sumFN]
    | cons a as ih =>
      have ha := List.nodup_cons.mp hnd
      simp only [sumFN, ih ha.2]
      by_cases heq : a = k
      · subst heq
        have hnot : a ∉ as := ha.1
        simp [hnot]
      · have hneb : (a == k) = false := beq_false_of_ne heq
        simp [hneb]
        by_cases hmem : k ∈ as
        · simp [hmem]
        · have hne' : k ≠ a := Ne.symm heq
          simp [hmem, hne']
  rw [hsplit (List.range m) List.nodup_range, if_pos (List.mem_range.mpr hk)]

/-! ## Parametric Board Constants & Score Identity (Arbitrary `n ≥ 1`) -/

def coord (n x : Nat) : Int := 2 * (x : Int) - ((n : Int) - 1)

def radCell (n s : Nat) : Int :=
  let rx := coord n (s / n)
  let cy := coord n (s % n)
  rx * rx + cy * cy

def groupList (n d : Nat) : List Nat :=
  (List.range (n * n)).filter (fun i => (i + 1) % d == 0)

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases Int.le_total 0 z with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have : 0 ≤ (-z) * (-z) := Int.mul_nonneg (by omega) (by omega)
    simpa [Int.neg_mul_neg] using this

theorem div_lt_of_lt_mul {x n : Nat} (hn : 0 < n) (hx : x < n * n) : x / n < n :=
  (Nat.div_lt_iff_lt_mul hn).mpr hx

def penaltyN (n : Nat) (phiL : List Int) (q : Nat → Nat) (d : Nat) : Int :=
  if 1 < (n * n) / d then
    let sx := sumFN (fun i => coord n (q i / n)) (groupList n d)
    let sy := sumFN (fun i => coord n (q i % n)) (groupList n d)
    nthD phiL d 0 * (sx * sx + sy * sy)
  else 0

theorem penaltyN_nonneg {n : Nat} {phiL : List Int}
    (hphi : phiL.all (fun x => decide (0 ≤ x)) = true) (q : Nat → Nat) (d : Nat) :
    0 ≤ penaltyN n phiL q d := by
  unfold penaltyN
  split
  · have hp : 0 ≤ nthD phiL d 0 := by
      by_cases hd : d < phiL.length
      · exact of_decide_eq_true (all_mem (p := fun x => decide (0 ≤ x)) hphi (mem_nthD phiL d 0 hd))
      · rw [nthD_out_of_bounds phiL d 0 (by omega)]; exact Int.le_refl 0
    exact Int.mul_nonneg hp (Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
  · exact Int.le_refl 0

def scoreLHS (n : Nat) (phiL wL : List Int) (q : Nat → Nat) : Int :=
  sumFN (fun i => nthD wL i 0 * radCell n (q i)) (List.range (n * n)) -
  sumFN (penaltyN n phiL q) (List.range (n * n / 2 + 1))

structure BijN (n : Nat) where
  f : Nat → Nat
  inv : Nat → Nat
  flt : ∀ i, i < n * n → f i < n * n
  invlt : ∀ s, s < n * n → inv s < n * n
  li : ∀ i, i < n * n → inv (f i) = i
  ri : ∀ s, s < n * n → f (inv s) = s

def ObeysPins (pins : List (Nat × Nat)) (q : Nat → Nat) : Prop :=
  ∀ p, p ∈ pins → q p.1 = p.2

def AvoidsForb (forbMs : List Nat) (q : Nat → Nat) : Prop :=
  ∀ i, (nthD forbMs i 0).testBit (q i) = false

/-! ## Bitmask ↔ Domain List Conversion -/

def maskOfAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | s :: ss => maskOfAux (acc ||| (1 <<< s)) ss

def maskOf (L : List Nat) : Nat := maskOfAux 0 L

theorem testBit_maskOfAux {acc : Nat} {L : List Nat} {k : Nat}
    (h : (maskOfAux acc L).testBit k = true) :
    acc.testBit k = true ∨ k ∈ L := by
  induction L generalizing acc with
  | nil => exact Or.inl h
  | cons x xs ih =>
    rcases ih h with h1 | h2
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hb
      · exact Or.inl ha
      · rw [Nat.testBit_shiftLeft] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have heq : k = x := by
          have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb.2
          omega
        exact Or.inr (heq ▸ List.Mem.head _)
    · exact Or.inr (List.Mem.tail _ h2)

theorem mem_of_maskOf {L : List Nat} {m k : Nat} (heq : maskOf L = m) (h : m.testBit k = true) :
    k ∈ L := by
  rw [← heq] at h
  rcases testBit_maskOfAux h with h0 | hm
  · simp at h0
  · exact hm

/-! ## Fast Parametric 1D Prefix-Potential Checking -/

def checkShift : List Int → Int → List Int → Bool
  | [], _, _ => true
  | p :: ps, r, q :: qs => decide (p + r ≤ q) && checkShift ps r qs
  | _ :: _, _, [] => false

theorem checkShift_sound {ps qs : List Int} {r : Int}
    (h : checkShift ps r qs = true) :
    ∀ z, z < ps.length → nthD ps z 0 + r ≤ nthD qs z 0 := by
  induction ps generalizing qs with
  | nil => intro _ hz; cases hz
  | cons p ps ih =>
    cases qs with
    | nil => simp [checkShift] at h
    | cons q qs =>
      simp only [checkShift, Bool.and_eq_true, decide_eq_true_eq] at h
      intro z hz
      cases z with
      | zero => exact h.1
      | succ k => exact ih h.2 k (Nat.lt_of_succ_lt_succ hz)

def checkRowShift (p row q : List Int) : Bool :=
  match row with
  | [] => true
  | r :: rs =>
    match q with
    | [] => checkShift p r []
    | _ :: q' => checkShift p r q && checkRowShift p rs q'

theorem checkRowShift_sound {p row q : List Int}
    (h : checkRowShift p row q = true) :
    ∀ z y, z < p.length → y < row.length →
      nthD p z 0 + nthD row y 0 ≤ nthD q (z + y) 0 := by
  induction row generalizing q with
  | nil => intro _ _ _ hy; cases hy
  | cons r rs ih =>
    intro z y hz hy
    cases q with
    | nil =>
      cases y with
      | zero =>
        simp only [nthD]
        exact checkShift_sound h z hz
      | succ _ =>
        cases p with
        | nil => cases hz
        | cons _ _ => cases h
    | cons q0 q' =>
      simp only [checkRowShift, Bool.and_eq_true] at h
      cases y with
      | zero => simpa [Nat.add_zero, nthD] using checkShift_sound h.1 z hz
      | succ k =>
        have hk := ih h.2 z k hz (Nat.lt_of_succ_lt_succ hy)
        have heq : z + (k + 1) = (z + k) + 1 := by omega
        rw [heq]; exact hk

def allNonnegRow : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && allNonnegRow xs

theorem allNonnegRow_sound {xs : List Int} (h : allNonnegRow xs = true) :
    ∀ y, 0 ≤ nthD xs y 0 := by
  induction xs with
  | nil => intro y; cases y <;> simp [nthD]
  | cons a as ih =>
    simp only [allNonnegRow, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y
    cases y with
    | zero => exact h.1
    | succ k => exact ih h.2 k

def checkLastAux (margin rate bias : Int) : Nat → List Int → Bool
  | _, [] => true
  | z, v :: vs =>
    let t := bias + 2 * (z : Int)
    decide (v ≤ margin + rate * (t * t)) && checkLastAux margin rate bias (z + 1) vs

theorem checkLastAux_sound {margin rate bias : Int} {start : Nat} {vs : List Int}
    (h : checkLastAux margin rate bias start vs = true) :
    ∀ k, k < vs.length →
      nthD vs k 0 ≤ margin + rate * ((bias + 2 * ((start + k : Nat) : Int)) * (bias + 2 * ((start + k : Nat) : Int))) := by
  induction vs generalizing start with
  | nil => intro _ hk; cases hk
  | cons v vs ih =>
    simp only [checkLastAux, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk
    cases k with
    | zero => simpa [Nat.add_zero, nthD] using h.1
    | succ j =>
      have hj := ih h.2 j (Nat.lt_of_succ_lt_succ hk)
      have heq : start + 1 + j = start + (j + 1) := by omega
      rw [heq] at hj; exact hj

def checkAxisAux (n : Nat) (margin rate bias : Int) (curLen : Nat) :
    List (List Int) → List (List Int) → Bool
  | [], [last] => (last.length == curLen) && checkLastAux margin rate bias 0 last
  | r :: rs, p :: q :: qs =>
    (r.length == n) && (p.length == curLen) && (q.length == curLen + (n - 1)) &&
    allNonnegRow r && checkRowShift p r q &&
    checkAxisAux n margin rate bias (curLen + (n - 1)) rs (q :: qs)
  | _, _ => false

def checkAxis (n : Nat) (margin rate bias : Int) (rows pots : List (List Int)) : Bool :=
  match pots with
  | [p0] :: ps => decide (0 ≤ p0) && checkAxisAux n margin rate bias 1 rows ([p0] :: ps)
  | _ => false

def sumAxisRows : List (List Int) → List Nat → Int
  | r :: rs, c :: cs => nthD r c 0 + sumAxisRows rs cs
  | _, _ => 0

def sumListNat : List Nat → Nat
  | [] => 0
  | c :: cs' => c + sumListNat cs'

theorem checkAxisAux_sound (n : Nat) (hn : 1 ≤ n) (margin rate bias : Int) (curLen : Nat)
    (rows pots : List (List Int))
    (h : checkAxisAux n margin rate bias curLen rows pots = true)
    (cs : List Nat) (hcl : cs.length = rows.length) (hcb : ∀ c, c ∈ cs → c < n)
    (acc : Int) (z : Nat)
    (hp : ∃ p ps, pots = p :: ps ∧ z < p.length ∧ acc ≤ nthD p z 0) :
    acc + sumAxisRows rows cs ≤
      margin + rate * ((bias + 2 * ((z + sumListNat cs : Nat) : Int)) * (bias + 2 * ((z + sumListNat cs : Nat) : Int))) := by
  induction rows generalizing curLen pots cs acc z with
  | nil =>
    cases pots with
    | nil => cases h
    | cons p ps =>
      cases ps with
      | nil =>
        cases cs with
        | nil =>
          simp only [checkAxisAux, Bool.and_eq_true, beq_iff_eq] at h
          rcases hp with ⟨p', ps', heq, hzl, hle⟩
          injection heq with hp' _
          subst hp'
          have hlast := checkLastAux_sound h.2 z hzl
          simp only [Nat.zero_add] at hlast
          simp only [sumAxisRows, sumListNat, Nat.add_zero, Int.add_zero]
          exact Int.le_trans hle hlast
        | cons _ _ => cases hcl
      | cons _ _ => cases h
  | cons r rs ih =>
    cases pots with
    | nil => cases h
    | cons p ps =>
      cases ps with
      | nil => cases h
      | cons q qs =>
        cases cs with
        | nil => cases hcl
        | cons c cs' =>
          simp only [checkAxisAux, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨⟨⟨⟨hrl, hpl⟩, hql⟩, _⟩, hshift⟩, hrest⟩
          rcases hp with ⟨p', ps', heq, hzl, hle⟩
          injection heq with hp' hps'
          subst hp' hps'
          have hcn : c < n := hcb c (List.Mem.head _)
          have hst := checkRowShift_sound hshift z c hzl (by rw [hrl]; exact hcn)
          have hz_next : z + c < q.length := by omega
          have hacc_next : acc + nthD r c 0 ≤ nthD q (z + c) 0 := by omega
          have hih := ih (curLen + (n - 1)) (q :: qs) hrest cs' (by simp at hcl; exact hcl)
            (fun x hx => hcb x (List.Mem.tail _ hx)) (acc + nthD r c 0) (z + c)
            ⟨q, qs, rfl, hz_next, hacc_next⟩
          have hzc : z + c + sumListNat cs' = z + sumListNat (c :: cs') := by
            simp only [sumListNat]; omega
          have hsr : acc + nthD r c 0 + sumAxisRows rs cs' = acc + sumAxisRows (r :: rs) (c :: cs') := by
            simp only [sumAxisRows]; omega
          rw [hzc, hsr] at hih
          exact hih

theorem checkAxisAux_rows_nonneg (n : Nat) (margin rate bias : Int) (curLen : Nat)
    (rows pots : List (List Int))
    (h : checkAxisAux n margin rate bias curLen rows pots = true) :
    ∀ j y, 0 ≤ nthD (nthD rows j []) y 0 := by
  induction rows generalizing curLen pots with
  | nil => intro j y; cases j <;> cases y <;> simp [nthD]
  | cons r rs ih =>
    cases pots with
    | nil => cases h
    | cons p ps =>
      cases ps with
      | nil => cases h
      | cons q qs =>
        simp only [checkAxisAux, Bool.and_eq_true] at h
        intro j y
        cases j with
        | zero => exact allNonnegRow_sound h.1.1.2 y
        | succ k => exact ih (curLen + (n - 1)) (q :: qs) h.2 k y

theorem checkAxis_bound {n : Nat} (hn : 1 ≤ n) {margin rate bias : Int} {rows pots : List (List Int)}
    (h : checkAxis n margin rate bias rows pots = true)
    (cs : List Nat) (hcl : cs.length = rows.length) (hcb : ∀ c, c ∈ cs → c < n) :
    sumAxisRows rows cs ≤
      margin + rate * ((bias + 2 * (sumListNat cs : Int)) * (bias + 2 * (sumListNat cs : Int))) := by
  cases pots with
  | nil => cases h
  | cons p ps =>
    cases p with
    | nil => cases h
    | cons p0 p' =>
      cases p' with
      | cons _ _ => cases h
      | nil =>
        simp only [checkAxis, Bool.and_eq_true, decide_eq_true_eq] at h
        have h0 := checkAxisAux_sound n hn margin rate bias 1 rows ([p0] :: ps) h.2 cs hcl hcb p0 0
          ⟨[p0], ps, rfl, Nat.succ_pos _, Int.le_refl p0⟩
        simp only [Nat.zero_add] at h0
        omega

theorem checkAxis_rows_nonneg {n : Nat} {margin rate bias : Int} {rows pots : List (List Int)}
    (h : checkAxis n margin rate bias rows pots = true) :
    ∀ j y, 0 ≤ nthD (nthD rows j []) y 0 := by
  cases pots with
  | nil => cases h
  | cons p ps =>
    cases p with
    | nil => cases h
    | cons p0 p' =>
      cases p' with
      | cons _ _ => cases h
      | nil =>
        simp only [checkAxis, Bool.and_eq_true] at h
        exact checkAxisAux_rows_nonneg n margin rate bias 1 rows ([p0] :: ps) h.2

theorem sumAxisRows_eq_range (rows : List (List Int)) (free : List Nat) (getC : Nat → Nat)
    (hlen : rows.length = free.length) :
    sumAxisRows rows (free.map getC) =
      sumFN (fun j => nthD (nthD rows j []) (getC (nthD free j 0)) 0) (List.range free.length) := by
  induction rows generalizing free with
  | nil => cases free with | nil => rfl | cons _ _ => cases hlen
  | cons r rs ih =>
    cases free with
    | nil => cases hlen
    | cons i is =>
      simp only [List.length_cons] at hlen
      simp only [List.map_cons, sumAxisRows, List.length_cons]
      rw [List.range_succ_eq_map, sumFN_cons]
      have hmap : ∀ (l : List Nat),
          sumFN (fun j => nthD (nthD (r :: rs) j []) (getC (nthD (i :: is) j 0)) 0) (l.map (· + 1)) =
          sumFN (fun j => nthD (nthD rs j []) (getC (nthD is j 0)) 0) l := by
        intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
      rw [hmap, ← ih is (by omega)]; rfl

theorem sumCoord_free_eq (n : Nat) (free : List Nat) (getC : Nat → Nat) :
    sumFN (fun i => coord n (getC i)) free =
      2 * (sumListNat (free.map getC) : Int) - (free.length : Int) * ((n : Int) - 1) := by
  induction free with
  | nil => simp [sumFN, sumListNat]
  | cons a as ih =>
    simp only [sumFN, List.map_cons, sumListNat, List.length_cons]
    have hmul : ((as.length + 1 : Nat) : Int) * ((n : Int) - 1) =
        (as.length : Int) * ((n : Int) - 1) + ((n : Int) - 1) := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    rw [ih, hmul]; unfold coord; omega

/-! ## Frozen Pin Lookup & Group Check -/

def lookupPin (pins : List (Nat × Nat)) (i : Nat) : Option Nat :=
  match pins with
  | [] => none
  | (k, v) :: rest => if k == i then some v else lookupPin rest i

theorem lookupPin_sound {pins : List (Nat × Nat)} {q : Nat → Nat}
    (ob : ObeysPins pins q) {i s : Nat} (h : lookupPin pins i = some s) : q i = s := by
  induction pins with
  | nil => cases h
  | cons p rest ih =>
    cases p with
    | mk k v =>
      simp only [lookupPin] at h
      split at h
      · have hk : k = i := beq_iff_eq.mp (by assumption)
        injection h with hv
        rw [← hk, ← hv]
        exact ob (k, v) (List.Mem.head _)
      · exact ih (fun p' hp' => ob p' (List.Mem.tail _ hp')) h

def frozenSumCoord (pins : List (Nat × Nat)) (frozen : List Nat) (getC : Nat → Int) : Int :=
  match frozen with
  | [] => 0
  | i :: is =>
    match lookupPin pins i with
    | some s => getC s + frozenSumCoord pins is getC
    | none => 0

def allPinned (pins : List (Nat × Nat)) (frozen : List Nat) : Bool :=
  frozen.all (fun i => (lookupPin pins i).isSome)

theorem frozenSumCoord_eq {pins : List (Nat × Nat)} {q : Nat → Nat}
    (ob : ObeysPins pins q) (frozen : List Nat) (getC : Nat → Int)
    (hp : allPinned pins frozen = true) :
    frozenSumCoord pins frozen getC = sumFN (fun i => getC (q i)) frozen := by
  induction frozen with
  | nil => rfl
  | cons i is ih =>
    simp only [allPinned, List.all_cons, Bool.and_eq_true] at hp
    cases hl : lookupPin pins i with
    | none => simp [hl] at hp
    | some s =>
      simp only [frozenSumCoord, hl, sumFN, lookupPin_sound ob hl]
      rw [ih hp.2]

def checkGroup (n d : Nat) (free frozen : List Nat) : Bool :=
  decide (1 < (n * n) / d) &&
  decide (d ≤ n * n / 2) &&
  let u := free ++ frozen
  isNodupB u &&
  (u.length == (groupList n d).length) &&
  u.all (fun i => decide (i < n * n) && ((i + 1) % d == 0))

theorem checkGroup_sound {n d : Nat} {free frozen : List Nat}
    (h : checkGroup n d free frozen = true) :
    1 < (n * n) / d ∧ d ≤ n * n / 2 ∧ free.Nodup ∧ frozen.Nodup ∧
    (∀ i, i ∈ free → i < n * n) ∧
    (∀ i, i ∈ frozen → i < n * n) ∧
    (∀ f : Nat → Int, sumFN f (groupList n d) = sumFN f free + sumFN f frozen) := by
  simp only [checkGroup, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hmany, hdHalf⟩, ⟨hndB, hlen⟩, hall⟩
  have hnd : (free ++ frozen).Nodup := isNodupB_sound hndB
  have hflt : ∀ i, i ∈ free ++ frozen → i < n * n := by
    intro i hi
    have hm := all_mem hall hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1
  have hsub : ∀ i, i ∈ free ++ frozen → i ∈ groupList n d := by
    intro i hi
    have hm := all_mem hall hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hm.1, beq_iff_eq.mpr hm.2⟩
  refine ⟨hmany, hdHalf, (List.nodup_append.mp hnd).1, (List.nodup_append.mp hnd).2.1,
    fun i hi => hflt i (List.mem_append_left _ hi),
    fun i hi => hflt i (List.mem_append_right _ hi), fun f => ?_⟩
  have heq : sumFN f (free ++ frozen) = sumFN f (groupList n d) :=
    sumFN_nodup_subset_eq hnd (List.Pairwise.filter _ List.nodup_range) hlen hsub
  rw [← heq, sumFN_append]

/-! ## `BandAny` (0, 1, 2, 3 Free Multiples for Arbitrary `n`) -/

def lookupInt (tbl : List (Nat × Int)) (s : Nat) : Int :=
  match tbl with
  | [] => 0
  | (k, v) :: rest => if k == s then v else lookupInt rest s

def allNonnegTbl (tbl : List (Nat × Int)) : Bool :=
  tbl.all (fun p => decide (0 ≤ p.2))

theorem lookupInt_nonneg {tbl : List (Nat × Int)} (h : allNonnegTbl tbl = true) (s : Nat) :
    0 ≤ lookupInt tbl s := by
  induction tbl with
  | nil => exact Int.le_refl 0
  | cons p rest ih =>
    simp only [allNonnegTbl, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold lookupInt
    split
    · exact h.1
    · exact ih h.2

theorem find_lookupInt_mem : ∀ (tbl : List (Nat × Int)) (k : Nat),
    k ∈ tbl.map Prod.fst → (k, lookupInt tbl k) ∈ tbl := by
  intro tbl k hk
  induction tbl with
  | nil => cases hk
  | cons p rest ih =>
    cases p with
    | mk k0 v0 =>
      unfold lookupInt
      by_cases heq : k0 = k
      · simp [heq]
      · simp only [beq_false_of_ne heq]
        simp only [List.map_cons, List.mem_cons] at hk
        rcases hk with rfl | hrest
        · exact absurd rfl heq
        · exact List.Mem.tail _ (ih hrest)

def checkPairs2 (n : Nat) (rate Z0 Z1 margin : Int) (rA rB : List (Nat × Int)) : Bool :=
  let c2 : Int := 2 * ((n : Int) - 1)
  rA.all fun (s, va) =>
    let sx := s / n; let sy := s % n
    rB.all fun (t, vb) =>
      if s == t then true else
      let dx : Int := 2 * ((sx + t / n : Nat) : Int) - c2 + Z0
      let dy : Int := 2 * ((sy + t % n : Nat) : Int) - c2 + Z1
      decide (va + vb ≤ margin + rate * (dx * dx + dy * dy))

theorem checkPairs2_sound {n : Nat} {rate Z0 Z1 margin : Int} {rA rB : List (Nat × Int)}
    (h : checkPairs2 n rate Z0 Z1 margin rA rB = true)
    {s t : Nat} (hne : s ≠ t) (hs : s ∈ rA.map Prod.fst) (ht : t ∈ rB.map Prod.fst) :
    lookupInt rA s + lookupInt rB t ≤
      margin + rate *
        ((2 * ((s / n + t / n : Nat) : Int) - 2 * ((n : Int) - 1) + Z0) *
         (2 * ((s / n + t / n : Nat) : Int) - 2 * ((n : Int) - 1) + Z0) +
         (2 * ((s % n + t % n : Nat) : Int) - 2 * ((n : Int) - 1) + Z1) *
         (2 * ((s % n + t % n : Nat) : Int) - 2 * ((n : Int) - 1) + Z1)) := by
  have h1 := all_mem h (find_lookupInt_mem rA s hs)
  have h2 := all_mem h1 (find_lookupInt_mem rB t ht)
  have hneb : (s == t) = false := beq_false_of_ne hne
  simpa [hneb] using h2

def check3AB (n : Nat) (rA rB : List (Nat × Int)) (potAB : List (List Int)) : Bool :=
  rA.all fun (s, va) =>
    let sx := s / n; let sy := s % n
    rB.all fun (t, vb) =>
      if s == t then true else
      let pv := nthD (nthD potAB (sx + t / n) []) (sy + t % n) (-1)
      decide (0 ≤ pv) && decide (va + vb ≤ pv)

def check3Cols (n : Nat) (rate Z0 Z1 margin : Int) (rC : List (Nat × Int)) (px py : Nat) : List Int → Bool
  | [] => true
  | pv :: pvs =>
    let c3 : Int := 3 * ((n : Int) - 1)
    let ok := if pv < 0 then true else
      rC.all fun (u, vc) =>
        let dx : Int := 2 * ((px + u / n : Nat) : Int) - c3 + Z0
        let dy : Int := 2 * ((py + u % n : Nat) : Int) - c3 + Z1
        decide (pv + vc ≤ margin + rate * (dx * dx + dy * dy))
    ok && check3Cols n rate Z0 Z1 margin rC px (py + 1) pvs

def check3Rows (n : Nat) (rate Z0 Z1 margin : Int) (rC : List (Nat × Int)) (px : Nat) : List (List Int) → Bool
  | [] => true
  | row :: rows =>
    check3Cols n rate Z0 Z1 margin rC px 0 row &&
    check3Rows n rate Z0 Z1 margin rC (px + 1) rows

theorem check3Cols_sound {n : Nat} {rate Z0 Z1 margin : Int} {rC : List (Nat × Int)}
    {px py0 : Nat} {row : List Int}
    (h : check3Cols n rate Z0 Z1 margin rC px py0 row = true)
    {py : Nat} (hpy : py < row.length) (hpv : 0 ≤ nthD row py (-1))
    {u : Nat} (hu : u ∈ rC.map Prod.fst) :
    nthD row py (-1) + lookupInt rC u ≤ margin + rate *
      ((2 * ((px + u / n : Nat) : Int) - 3 * ((n : Int) - 1) + Z0) *
       (2 * ((px + u / n : Nat) : Int) - 3 * ((n : Int) - 1) + Z0) +
       (2 * ((py0 + py + u % n : Nat) : Int) - 3 * ((n : Int) - 1) + Z1) *
       (2 * ((py0 + py + u % n : Nat) : Int) - 3 * ((n : Int) - 1) + Z1)) := by
  induction row generalizing py0 py with
  | nil => cases hpy
  | cons pv pvs ih =>
    simp only [check3Cols, Bool.and_eq_true] at h
    cases py with
    | zero =>
      simp only [nthD] at hpv ⊢
      have hnot : ¬ (pv < 0) := by omega
      rw [if_neg hnot] at h
      have hmem := all_mem h.1 (find_lookupInt_mem rC u hu)
      simpa [Nat.add_zero] using hmem
    | succ k =>
      have hk := ih h.2 (Nat.lt_of_succ_lt_succ hpy) hpv
      have heq : py0 + 1 + k = py0 + (k + 1) := by omega
      rw [heq] at hk; exact hk

theorem check3Rows_sound {n : Nat} {rate Z0 Z1 margin : Int} {rC : List (Nat × Int)}
    {px0 : Nat} {potAB : List (List Int)}
    (h : check3Rows n rate Z0 Z1 margin rC px0 potAB = true)
    {px py : Nat} (hpx : px < potAB.length) (hpy : py < (nthD potAB px []).length)
    (hpv : 0 ≤ nthD (nthD potAB px []) py (-1))
    {u : Nat} (hu : u ∈ rC.map Prod.fst) :
    nthD (nthD potAB px []) py (-1) + lookupInt rC u ≤ margin + rate *
      ((2 * ((px0 + px + u / n : Nat) : Int) - 3 * ((n : Int) - 1) + Z0) *
       (2 * ((px0 + px + u / n : Nat) : Int) - 3 * ((n : Int) - 1) + Z0) +
       (2 * ((py + u % n : Nat) : Int) - 3 * ((n : Int) - 1) + Z1) *
       (2 * ((py + u % n : Nat) : Int) - 3 * ((n : Int) - 1) + Z1)) := by
  induction potAB generalizing px0 px with
  | nil => cases hpx
  | cons row rows ih =>
    simp only [check3Rows, Bool.and_eq_true] at h
    cases px with
    | zero =>
      simp only [nthD] at hpv ⊢
      have hk := check3Cols_sound h.1 hpy hpv hu
      simpa [Nat.add_zero] using hk
    | succ k =>
      have hk := ih h.2 (Nat.lt_of_succ_lt_succ hpx) hpy hpv
      have heq : px0 + 1 + k = px0 + (k + 1) := by omega
      rw [heq] at hk; exact hk

inductive BandAny where
  | b0 (d : Nat) (rate Z0 Z1 : Int) (frozen : List Nat)
  | b1 (d : Nat) (rate bX bY : Int) (free frozen : List Nat)
       (rX rY pX pY : List (List Int)) (mX mY : Int)
  | b2 (d : Nat) (rate Z0 Z1 margin : Int) (a b : Nat) (frozen : List Nat)
       (rA rB : List (Nat × Int))
  | b3 (d : Nat) (rate Z0 Z1 margin : Int) (a b c : Nat) (frozen : List Nat)
       (rA rB rC : List (Nat × Int)) (potAB : List (List Int))

def BandAny.d : BandAny → Nat
  | .b0 d _ _ _ _ => d
  | .b1 d _ _ _ _ _ _ _ _ _ _ _ => d
  | .b2 d _ _ _ _ _ _ _ _ _ => d
  | .b3 d _ _ _ _ _ _ _ _ _ _ _ _ => d

def BandAny.margin : BandAny → Int
  | .b0 _ rate Z0 Z1 _ => -rate * (Z0 * Z0 + Z1 * Z1)
  | .b1 _ _ _ _ _ _ _ _ _ _ mX mY => mX + mY
  | .b2 _ _ _ _ m _ _ _ _ _ => m
  | .b3 _ _ _ _ m _ _ _ _ _ _ _ _ => m

def BandAny.grant (n : Nat) (band : BandAny) (i s : Nat) : Int :=
  match band with
  | .b0 _ _ _ _ _ => 0
  | .b1 _ _ _ _ free _ rX rY _ _ _ _ =>
    let rec go (f : List Nat) (xs ys : List (List Int)) : Int :=
      match f, xs, ys with
      | k :: ks, rx :: rxs, ry :: rys =>
        if k == i then nthD rx (s / n) 0 + nthD ry (s % n) 0 else go ks rxs rys
      | _, _, _ => 0
    go free rX rY
  | .b2 _ _ _ _ _ a b _ rA rB =>
    (if i == a then lookupInt rA s else 0) + (if i == b then lookupInt rB s else 0)
  | .b3 _ _ _ _ _ a b c _ rA rB rC _ =>
    (if i == a then lookupInt rA s else 0) +
    (if i == b then lookupInt rB s else 0) +
    (if i == c then lookupInt rC s else 0)

def checkDomCovers (domL : List (List Nat)) (i : Nat) (tbl : List (Nat × Int)) : Bool :=
  (nthD domL i []).all (fun s => (tbl.map Prod.fst).contains s)

theorem checkDomCovers_sound {domL : List (List Nat)} {i : Nat} {tbl : List (Nat × Int)}
    (h : checkDomCovers domL i tbl = true) {s : Nat} (hs : s ∈ nthD domL i []) :
    s ∈ tbl.map Prod.fst :=
  (contains_eq_true_iff _ _).mp (all_mem h hs)

def BandAny.verify (n : Nat) (phiL : List Int) (pins : List (Nat × Nat))
    (domL : List (List Nat)) (scale : Int) : BandAny → Bool
  | .b0 d rate Z0 Z1 frozen =>
    (rate == scale * nthD phiL d 0) &&
    checkGroup n d [] frozen &&
    allPinned pins frozen &&
    (Z0 == frozenSumCoord pins frozen (fun s => coord n (s / n))) &&
    (Z1 == frozenSumCoord pins frozen (fun s => coord n (s % n)))
  | .b1 d rate bX bY free frozen rX rY pX pY mX mY =>
    (rate == scale * nthD phiL d 0) &&
    checkGroup n d free frozen &&
    allPinned pins frozen &&
    (bX == frozenSumCoord pins frozen (fun s => coord n (s / n)) - (free.length : Int) * ((n : Int) - 1)) &&
    (bY == frozenSumCoord pins frozen (fun s => coord n (s % n)) - (free.length : Int) * ((n : Int) - 1)) &&
    (rX.length == free.length) && (rY.length == free.length) &&
    checkAxis n mX rate bX rX pX && checkAxis n mY rate bY rY pY
  | .b2 d rate Z0 Z1 margin a b frozen rA rB =>
    (rate == scale * nthD phiL d 0) &&
    checkGroup n d [a, b] frozen &&
    allPinned pins frozen &&
    (Z0 == frozenSumCoord pins frozen (fun s => coord n (s / n))) &&
    (Z1 == frozenSumCoord pins frozen (fun s => coord n (s % n))) &&
    allNonnegTbl rA && allNonnegTbl rB &&
    checkDomCovers domL a rA && checkDomCovers domL b rB &&
    checkPairs2 n rate Z0 Z1 margin rA rB
  | .b3 d rate Z0 Z1 margin a b c frozen rA rB rC potAB =>
    (rate == scale * nthD phiL d 0) &&
    checkGroup n d [a, b, c] frozen &&
    allPinned pins frozen &&
    (Z0 == frozenSumCoord pins frozen (fun s => coord n (s / n))) &&
    (Z1 == frozenSumCoord pins frozen (fun s => coord n (s % n))) &&
    allNonnegTbl rA && allNonnegTbl rB && allNonnegTbl rC &&
    checkDomCovers domL a rA && checkDomCovers domL b rB && checkDomCovers domL c rC &&
    (potAB.length == 2 * n - 1) && potAB.all (fun row => row.length == 2 * n - 1) &&
    check3AB n rA rB potAB && check3Rows n rate Z0 Z1 margin rC 0 potAB

end DelacorteS2Any
