import FirstSixCert
import Singular

set_option maxRecDepth 4096

/-! Full formalization of `a22886/low-dim-ASEP-APPT`, Lemma `lem:coverage`
(`main.tex:3119-3142`, `checks/cases.py`):

1. Exact 256-mask enumeration of subsets `G ⊆ {1, ..., 8}` omitting at least one of `{1, 7, 8}`:
   - Type S: `1 ≤ |G| ≤ 3` (91 subsets)
   - Type D: `6 ∈ G ∧ |G| ≤ 5` (94 subsets)
   Total: 185 `(GapType, G)` labels (`neededLabels`).
2. Pure kernel verification (`rfl` / structural `List.Perm`, ZERO `native_decide`,
   ZERO `Lean.ofReduceBool`) that these 185 labels partition with exact multiplicity 1 into:
   - `Qutrit.FirstSix.Cert.profiles` (69 profiles: 38 S + 31 D) plus the 3 separate S cases
     `[2]`, `[1, 2]`, `[5]` = all 72 `G ⊆ {1, ..., 6}` cases (41 S + 31 D);
   - The 2 separate S singletons `[7]`, `[8]` (and 0 Type-D singletons in `{7, 8}`);
   - The 48 S cases meeting `{7, 8}` (plus the 13 additional test-6 calls when `6 ∈ G`)
     matching `single.PROFILES` (`singleProfiles`, 61 pairs);
   - The 63 D cases meeting `{7, 8}` matching `double.PROFILES` (`doubleProfiles`, 63 sets).
3. Direct semantic bridge to `Qutrit.Residual` (`Singular.lean`) and the gap set
   `gapSet x = {k ∈ {1, ..., 8} | x (k - 1) > x k}` of `x : Qutrit.Spec`, proving that every
   antitone / feasible `Residual x` has its `(GapType, gapSet x)` and active Hildebrand test(s)
   (`Active (H x 5 6)` for test 7, `Active (H x 6 5)` for test 6) covered by one of the
   dispatched verification families. -/

namespace Qutrit.CasesCoverage
open Qutrit

/-! ### 1. Exact 256-mask enumeration and `cases.py` label definitions -/

inductive GapType
  | S
  | D
  deriving DecidableEq, Repr

abbrev Label := GapType × List Nat

/-- Decode an 8-bit mask `m < 256` into a strictly increasing subset of `{1, ..., 8}`. -/
def maskToSet (m : Nat) : List Nat :=
  (if m.testBit 0 then [1] else []) ++
  (if m.testBit 1 then [2] else []) ++
  (if m.testBit 2 then [3] else []) ++
  (if m.testBit 3 then [4] else []) ++
  (if m.testBit 4 then [5] else []) ++
  (if m.testBit 5 then [6] else []) ++
  (if m.testBit 6 then [7] else []) ++
  (if m.testBit 7 then [8] else [])

/-- All `2^8 = 256` subsets of `{1, ..., 8}`. -/
def allSubsets : List (List Nat) :=
  (List.range 256).map maskToSet

/-- Subsets omitting at least one of `{1, 7, 8}`. -/
def omitsOneOf178 (G : List Nat) : Bool :=
  !(decide (1 ∈ G) && decide (7 ∈ G) && decide (8 ∈ G))

/-- Type S gap-set predicate: nonempty, `|G| ≤ 3`, omitting at least one of `{1, 7, 8}`. -/
def isTypeS (G : List Nat) : Bool :=
  !G.isEmpty && decide (G.length ≤ 3) && omitsOneOf178 G

/-- Type D gap-set predicate: `6 ∈ G`, `|G| ≤ 5`, omitting at least one of `{1, 7, 8}`. -/
def isTypeD (G : List Nat) : Bool :=
  decide (6 ∈ G) && decide (G.length ≤ 5) && omitsOneOf178 G

/-- Subsets `G ⊆ {1, ..., 6}` (i.e. avoiding `{7, 8}`). -/
def inFirstSix (G : List Nat) : Bool :=
  !(decide (7 ∈ G) || decide (8 ∈ G))

/-- Subsets meeting `{7, 8}`. -/
def meets78 (G : List Nat) : Bool :=
  decide (7 ∈ G) || decide (8 ∈ G)

/-- Singletons `[7]` or `[8]`. -/
def isSingleton78 (G : List Nat) : Bool :=
  G == [7] || G == [8]

/-- Other subsets meeting `{7, 8}` besides `[7]` and `[8]`. -/
def isOtherMeeting78 (G : List Nat) : Bool :=
  meets78 G && !isSingleton78 G

/-- All 91 Type-S subsets from the 256-mask enumeration. -/
def neededS : List (List Nat) :=
  allSubsets.filter isTypeS

/-- All 94 Type-D subsets from the 256-mask enumeration. -/
def neededD : List (List Nat) :=
  allSubsets.filter isTypeD

/-- Exact `needed` list of `(kind, G)` labels as constructed by `checks/cases.py`. -/
def neededLabels : List Label :=
  allSubsets.flatMap fun G =>
    if G.isEmpty || (decide (1 ∈ G) && decide (7 ∈ G) && decide (8 ∈ G)) then []
    else
      (if G.length ≤ 3 then [(GapType.S, G)] else []) ++
      (if 6 ∈ G ∧ G.length ≤ 5 then [(GapType.D, G)] else [])

/-! ### 2. Profile tables from `first_six.py`, `single.py`, `double.py`, and separate cases -/

/-- The 3 separate Type-S cases in `{1, ..., 6}` (`lem:spikes` and `lem:five-gap`). -/
def separateFirstSixS : List (List Nat) :=
  [[2], [1, 2], [5]]

/-- The 2 separate Type-S singletons `[7]` and `[8]`. -/
def separateSingletonsS : List (List Nat) :=
  [[7], [8]]

/-- All 5 separate Type-S cases `((7,), (8,), (2,), (1, 2), (5,))` in `checks/cases.py`. -/
def separateFiveS : List (List Nat) :=
  [[7], [8], [2], [1, 2], [5]]

/-- Exact 61 `(G, σ)` profiles of `checks/single.py` (`single.PROFILES`). -/
def singleProfiles : List (List Nat × Nat) :=
  [([1, 8], 7), ([2, 8], 7), ([3, 8], 7), ([4, 8], 7), ([5, 8], 7),
   ([6, 8], 7), ([6, 8], 6), ([7, 8], 7),
   ([1, 2, 8], 7), ([1, 3, 8], 7), ([1, 4, 8], 7), ([1, 5, 8], 7),
   ([1, 6, 8], 7), ([1, 6, 8], 6),
   ([2, 3, 8], 7), ([2, 4, 8], 7), ([2, 5, 8], 7),
   ([2, 6, 8], 7), ([2, 6, 8], 6), ([2, 7, 8], 7),
   ([3, 4, 8], 7), ([3, 5, 8], 7), ([3, 6, 8], 7), ([3, 6, 8], 6), ([3, 7, 8], 7),
   ([4, 5, 8], 7), ([4, 6, 8], 7), ([4, 6, 8], 6), ([4, 7, 8], 7),
   ([5, 6, 8], 7), ([5, 6, 8], 6), ([5, 7, 8], 7),
   ([6, 7, 8], 7), ([6, 7, 8], 6),
   ([1, 7], 7), ([2, 7], 7), ([3, 7], 7), ([4, 7], 7), ([5, 7], 7),
   ([6, 7], 7), ([6, 7], 6),
   ([1, 2, 7], 7), ([1, 3, 7], 7), ([1, 4, 7], 7), ([1, 5, 7], 7),
   ([1, 6, 7], 7), ([1, 6, 7], 6),
   ([2, 3, 7], 7), ([2, 4, 7], 7), ([2, 5, 7], 7),
   ([2, 6, 7], 7), ([2, 6, 7], 6),
   ([3, 4, 7], 7), ([3, 5, 7], 7), ([3, 6, 7], 7), ([3, 6, 7], 6),
   ([4, 5, 7], 7), ([4, 6, 7], 7), ([4, 6, 7], 6),
   ([5, 6, 7], 7), ([5, 6, 7], 6)]

/-- Exact 63 `G` profiles of `checks/double.py` (`double.PROFILES`). -/
def doubleProfiles : List (List Nat) :=
  [[6, 7], [1, 6, 7], [2, 6, 7], [3, 6, 7], [4, 6, 7], [5, 6, 7],
   [1, 2, 6, 7], [1, 3, 6, 7], [1, 4, 6, 7], [1, 5, 6, 7],
   [2, 3, 6, 7], [2, 4, 6, 7], [2, 5, 6, 7],
   [3, 4, 6, 7], [3, 5, 6, 7], [4, 5, 6, 7],
   [1, 2, 3, 6, 7], [1, 2, 4, 6, 7], [1, 2, 5, 6, 7],
   [1, 3, 4, 6, 7], [1, 3, 5, 6, 7], [1, 4, 5, 6, 7],
   [2, 3, 4, 6, 7], [2, 3, 5, 6, 7], [2, 4, 5, 6, 7], [3, 4, 5, 6, 7],
   [6, 8], [1, 6, 8], [2, 6, 8], [3, 6, 8], [4, 6, 8], [5, 6, 8],
   [1, 2, 6, 8], [1, 3, 6, 8], [1, 4, 6, 8], [1, 5, 6, 8],
   [2, 3, 6, 8], [2, 4, 6, 8], [2, 5, 6, 8],
   [3, 4, 6, 8], [3, 5, 6, 8], [4, 5, 6, 8],
   [1, 2, 3, 6, 8], [1, 2, 4, 6, 8], [1, 2, 5, 6, 8],
   [1, 3, 4, 6, 8], [1, 3, 5, 6, 8], [1, 4, 5, 6, 8],
   [2, 3, 4, 6, 8], [2, 3, 5, 6, 8], [2, 4, 5, 6, 8], [3, 4, 5, 6, 8],
   [6, 7, 8], [2, 6, 7, 8], [3, 6, 7, 8], [4, 6, 7, 8], [5, 6, 7, 8],
   [2, 3, 6, 7, 8], [2, 4, 6, 7, 8], [2, 5, 6, 7, 8],
   [3, 4, 6, 7, 8], [3, 5, 6, 7, 8], [4, 5, 6, 7, 8]]

/-- Exact `found` label list assembled in `checks/cases.py`. -/
def foundLabels : List Label :=
  (separateFiveS.map fun G => (GapType.S, G)) ++
  (FirstSix.Cert.profiles.map fun p => (if p.1 then GapType.D else GapType.S, p.2)) ++
  (doubleProfiles.map fun G => (GapType.D, G)) ++
  ((singleProfiles.filter fun p => p.2 == 7).map fun p => (GapType.S, p.1))

/-- The 13 `extra` test-6 calls extracted from `singleProfiles` in `checks/cases.py`. -/
def extraTest6 : List (List Nat) :=
  (singleProfiles.filter fun p => p.2 == 6).map Prod.fst

/-- The 13 Type-S gap sets requiring an additional test-6 call (`6 ∈ G` and meeting `{7, 8}`). -/
def requireTest6 : List (List Nat) :=
  neededS.filter fun G => decide (6 ∈ G) && meets78 G

/-! ### 3. Pure kernel (`rfl`) count theorems matching `lem:coverage` and `cases.py` -/

theorem allSubsets_length : allSubsets.length = 256 := rfl
theorem neededS_length : neededS.length = 91 := rfl
theorem neededD_length : neededD.length = 94 := rfl
theorem neededLabels_length : neededLabels.length = 185 := rfl
theorem foundLabels_length : foundLabels.length = 185 := rfl

/-- Partition table of `main.tex:3126-3133`: `41 + 2 + 48 = 91` (S) and `31 + 0 + 63 = 94` (D). -/
theorem table_S_firstSix_count : (neededS.filter inFirstSix).length = 41 := rfl
theorem table_D_firstSix_count : (neededD.filter inFirstSix).length = 31 := rfl
theorem table_S_singletons78_count : (neededS.filter isSingleton78).length = 2 := rfl
theorem table_D_singletons78_count : (neededD.filter isSingleton78).length = 0 := rfl
theorem table_S_otherMeeting78_count : (neededS.filter isOtherMeeting78).length = 48 := rfl
theorem table_D_meeting78_count : (neededD.filter meets78).length = 63 := rfl

/-- Exact counts of `FirstSix.Cert.profiles` (69 = 38 S + 31 D), `singleProfiles` (61 = 48 + 13),
and `doubleProfiles` (63). -/
theorem firstSix_profiles_count : FirstSix.Cert.profiles.length = 69 := rfl
theorem firstSix_S_count : (FirstSix.Cert.profiles.filter fun p => !p.1).length = 38 := rfl
theorem firstSix_D_count : (FirstSix.Cert.profiles.filter fun p => p.1).length = 31 := rfl
theorem singleProfiles_count : singleProfiles.length = 61 := rfl
theorem singleProfiles_test7_count :
    (singleProfiles.filter fun p => p.2 == 7).length = 48 := rfl
theorem singleProfiles_test6_count : extraTest6.length = 13 := rfl
theorem requireTest6_count : requireTest6.length = 13 := rfl
theorem doubleProfiles_count : doubleProfiles.length = 63 := rfl
theorem singleProfiles_valid_tests :
    singleProfiles.all (fun p => p.2 == 7 || p.2 == 6) = true := rfl

/-! ### 4. Fast pure-kernel (`rfl`) `List.Perm` and `List.Nodup` engine -/

private def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

private def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

private theorem insertBy_perm {α : Type} (le : α → α → Bool) (x : α) :
    ∀ l : List α, (insertBy le x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertBy
    split
    · exact List.Perm.refl _
    · exact ((insertBy_perm le x ys).cons y).trans (List.Perm.swap x y ys)

private theorem sortBy_perm {α : Type} (le : α → α → Bool) :
    ∀ l : List α, (sortBy le l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertBy_perm le x (sortBy le xs)).trans ((sortBy_perm le xs).cons x)

private theorem perm_of_sortBy_eq {α : Type} (le : α → α → Bool) {l₁ l₂ : List α}
    (h : sortBy le l₁ = sortBy le l₂) : l₁.Perm l₂ :=
  (sortBy_perm le l₁).symm.trans (h ▸ sortBy_perm le l₂)

private def strictAdj {α : Type} (key : α → Nat) : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (key x < key y) && strictAdj key (y :: rest)

private theorem strictAdj_spec {α : Type} (key : α → Nat) :
    ∀ l : List α, strictAdj key l = true →
      l.Nodup ∧ ∀ x y, l = x :: y → False → True := by
  intro l _
  exact ⟨by
    suffices haux : ∀ m : List α, strictAdj key m = true →
        m.Nodup ∧ ∀ a rest, m = a :: rest → ∀ z ∈ rest, key a < key z from
      (haux l ‹_›).1
    intro m
    induction m with
    | nil =>
      intro _
      exact ⟨List.nodup_nil, fun _ _ h => by cases h⟩
    | cons a tail ih =>
      cases tail with
      | nil =>
        intro _
        refine ⟨List.nodup_singleton a, fun x rest h z hz => ?_⟩
        cases h
        cases hz
      | cons b rest =>
        intro hs
        simp only [strictAdj, Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨hab, htail⟩ := hs
        obtain ⟨hnd_tail, hlt_tail⟩ := ih htail
        have hall : ∀ z ∈ b :: rest, key a < key z := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzr
          · exact hab
          · exact Nat.lt_trans hab (hlt_tail b rest rfl z hzr)
        have hnotmem : a ∉ b :: rest := by
          intro hmem
          exact Nat.lt_irrefl (key a) (hall a hmem)
        refine ⟨List.Nodup.cons hnotmem hnd_tail, fun x r h z hz => ?_⟩
        cases h
        exact hall z hz, fun _ _ _ h => False.elim h⟩

private theorem nodup_of_strictAdj_sortBy {α : Type} (key : α → Nat) {l : List α}
    (h : strictAdj key (sortBy (fun a b => decide (key a ≤ key b)) l) = true) :
    l.Nodup :=
  ((strictAdj_spec key _ h).1).perm (sortBy_perm _ l)

/-- Encode a subset of `{1, ..., 8}` into a natural-number key for fast sorting. -/
def setKey (G : List Nat) : Nat :=
  G.foldl (fun acc k => acc * 10 + k) 0

def labelKey (p : Label) : Nat :=
  (match p.1 with | GapType.S => 0 | GapType.D => 1000000000) + setKey p.2

def singleKey (p : List Nat × Nat) : Nat :=
  setKey p.1 * 10 + p.2

/-! ### 5. Exact multiplicity-preserving partition theorems (`found == needed`, `extra == require6`) -/

/-- All 256 mask-decoded subsets of `{1, ..., 8}` are pairwise distinct. -/
theorem allSubsets_nodup : allSubsets.Nodup :=
  nodup_of_strictAdj_sortBy setKey rfl

/-- All 185 needed `(GapType, G)` labels are pairwise distinct. -/
theorem neededLabels_nodup : neededLabels.Nodup :=
  nodup_of_strictAdj_sortBy labelKey rfl

/-- Main multiset identity of `checks/cases.py`: `foundLabels` is an exact permutation of
`neededLabels` (every one of the 185 labels occurs with multiplicity 1 on both sides). -/
theorem foundLabels_perm_neededLabels : foundLabels.Perm neededLabels :=
  perm_of_sortBy_eq (fun a b => decide (labelKey a ≤ labelKey b)) rfl

theorem foundLabels_nodup : foundLabels.Nodup :=
  neededLabels_nodup.perm foundLabels_perm_neededLabels.symm

theorem foundLabels_count_eq (lbl : Label) :
    foundLabels.count lbl = neededLabels.count lbl :=
  foundLabels_perm_neededLabels.count_eq lbl

theorem mem_foundLabels_iff (lbl : Label) :
    lbl ∈ foundLabels ↔ lbl ∈ neededLabels :=
  foundLabels_perm_neededLabels.mem_iff

/-- `neededLabels` is an exact permutation of `(S, neededS) ++ (D, neededD)`. -/
theorem neededLabels_perm_split :
    neededLabels.Perm
      ((neededS.map fun G => (GapType.S, G)) ++ (neededD.map fun G => (GapType.D, G))) :=
  perm_of_sortBy_eq (fun a b => decide (labelKey a ≤ labelKey b)) rfl

/-- Row 1 (`G ⊆ {1, ..., 6}`): the 38 `FirstSix.Cert.profiles` with `two = false` plus the
3 separate Type-S cases `[2], [1, 2], [5]` form an exact permutation of the 41 Type-S subsets
in `{1, ..., 6}`. -/
theorem firstSix_S_partition :
    (((FirstSix.Cert.profiles.filter fun p => !p.1).map Prod.snd) ++ separateFirstSixS).Perm
      (neededS.filter inFirstSix) :=
  perm_of_sortBy_eq (fun a b => decide (setKey a ≤ setKey b)) rfl

/-- Row 1 (`G ⊆ {1, ..., 6}`): the 31 `FirstSix.Cert.profiles` with `two = true` form an exact
permutation of the 31 Type-D subsets in `{1, ..., 6}`. -/
theorem firstSix_D_partition :
    ((FirstSix.Cert.profiles.filter fun p => p.1).map Prod.snd).Perm
      (neededD.filter inFirstSix) :=
  perm_of_sortBy_eq (fun a b => decide (setKey a ≤ setKey b)) rfl

/-- All 72 `G ⊆ {1, ..., 6}` labels (41 S + 31 D) partition into the 69 `FirstSix.Cert.profiles`
plus the 3 separate Type-S cases `[2], [1, 2], [5]`. -/
theorem firstSix_all72_partition :
    ((FirstSix.Cert.profiles.map fun p => (if p.1 then GapType.D else GapType.S, p.2)) ++
      (separateFirstSixS.map fun G => (GapType.S, G))).Perm
      (neededLabels.filter fun lbl => inFirstSix lbl.2) :=
  perm_of_sortBy_eq (fun a b => decide (labelKey a ≤ labelKey b)) rfl

/-- Row 2 (`G = [7]` or `[8]`): exact match with `separateSingletonsS = [[7], [8]]` and empty D. -/
theorem singletons78_S_partition :
    (neededS.filter isSingleton78).Perm separateSingletonsS :=
  perm_of_sortBy_eq (fun a b => decide (setKey a ≤ setKey b)) rfl

theorem singletons78_D_empty :
    neededD.filter isSingleton78 = [] := rfl

/-- Row 3 Type S (test 7): the 48 `(G, 7)` entries of `singleProfiles` form an exact permutation
of the 48 non-singleton Type-S subsets meeting `{7, 8}`. -/
theorem singleProfiles_test7_partition :
    ((singleProfiles.filter fun p => p.2 == 7).map Prod.fst).Perm
      (neededS.filter isOtherMeeting78) :=
  perm_of_sortBy_eq (fun a b => decide (setKey a ≤ setKey b)) rfl

/-- Row 3 Type S (additional test-6 calls, `extra == require6` in `checks/cases.py`):
the 13 `(G, 6)` entries of `singleProfiles` form an exact permutation of `requireTest6`. -/
theorem singleProfiles_test6_partition :
    extraTest6.Perm requireTest6 :=
  perm_of_sortBy_eq (fun a b => decide (setKey a ≤ setKey b)) rfl

/-- Full 61-pair characterization of `singleProfiles` (`48` test-7 calls + `13` test-6 calls). -/
theorem singleProfiles_full_partition :
    singleProfiles.Perm
      (((neededS.filter isOtherMeeting78).map fun G => (G, 7)) ++
        (requireTest6.map fun G => (G, 6))) :=
  perm_of_sortBy_eq (fun a b => decide (singleKey a ≤ singleKey b)) rfl

/-- Row 3 Type D: the 63 `doubleProfiles` form an exact permutation of the 63 Type-D subsets
meeting `{7, 8}`. -/
theorem doubleProfiles_partition :
    doubleProfiles.Perm (neededD.filter meets78) :=
  perm_of_sortBy_eq (fun a b => decide (setKey a ≤ setKey b)) rfl

/-! ### 6. Connection to `Qutrit.Residual` (`Singular.lean`) and gap sets of `x : Spec` -/

/-- Exact 1-indexed gap set `G = {k ∈ {1, ..., 8} | x (k - 1) > x k}` of `x : Spec`,
represented in strictly increasing order. -/
noncomputable def gapSet (x : Spec) : List Nat :=
  open Classical in
  (if x 1 < x 0 then [1] else []) ++
  (if x 2 < x 1 then [2] else []) ++
  (if x 3 < x 2 then [3] else []) ++
  (if x 4 < x 3 then [4] else []) ++
  (if x 5 < x 4 then [5] else []) ++
  (if x 6 < x 5 then [6] else []) ++
  (if x 7 < x 6 then [7] else []) ++
  (if x 8 < x 7 then [8] else [])

theorem mem_gapSet_iff (x : Spec) (k : Nat) :
    k ∈ gapSet x ↔
      ∃ hk1 : 1 ≤ k, ∃ hk8 : k ≤ 8, x ⟨k, by omega⟩ < x ⟨k - 1, by omega⟩ := by
  classical
  constructor
  · intro hm
    simp only [gapSet, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hm
    rcases hm with (((((((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨h, rfl⟩) |
      ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨h, rfl⟩)
    all_goals exact ⟨by omega, by omega, h⟩
  · rintro ⟨hk1, hk8, hlt⟩
    simp only [gapSet, List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hlt, rfl⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hlt, rfl⟩))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hlt, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hlt, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hlt, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hlt, rfl⟩))
    · exact Or.inl (Or.inr ⟨hlt, rfl⟩)
    · exact Or.inr ⟨hlt, rfl⟩

private theorem testBit_zero_add_two_mul (b : Bool) (r : Nat) :
    ((if b then 1 else 0) + 2 * r).testBit 0 = b := by
  cases b <;> simp [Nat.testBit]

private theorem testBit_succ_add_two_mul (b : Bool) (r n : Nat) :
    ((if b then 1 else 0) + 2 * r).testBit (n + 1) = r.testBit n := by
  cases b
  · simp [Nat.testBit_succ]
  · simp only [↓reduceIte, Nat.testBit_succ]
    congr 1; omega

/-- Every `x : Spec` has its `gapSet x` appearing among the 256 mask subsets `allSubsets`. -/
theorem gapSet_mem_allSubsets (x : Spec) : gapSet x ∈ allSubsets := by
  classical
  let b0 := decide (x 1 < x 0)
  let b1 := decide (x 2 < x 1)
  let b2 := decide (x 3 < x 2)
  let b3 := decide (x 4 < x 3)
  let b4 := decide (x 5 < x 4)
  let b5 := decide (x 6 < x 5)
  let b6 := decide (x 7 < x 6)
  let b7 := decide (x 8 < x 7)
  let m : Nat :=
    (if b0 then 1 else 0) + 2 * ((if b1 then 1 else 0) + 2 * ((if b2 then 1 else 0) +
      2 * ((if b3 then 1 else 0) + 2 * ((if b4 then 1 else 0) + 2 * ((if b5 then 1 else 0) +
        2 * ((if b6 then 1 else 0) + 2 * (if b7 then 1 else 0)))))))
  have hm_lt : m < 256 := by
    have h0 : (if b0 then 1 else 0) ≤ 1 := by split <;> omega
    have h1 : (if b1 then 1 else 0) ≤ 1 := by split <;> omega
    have h2 : (if b2 then 1 else 0) ≤ 1 := by split <;> omega
    have h3 : (if b3 then 1 else 0) ≤ 1 := by split <;> omega
    have h4 : (if b4 then 1 else 0) ≤ 1 := by split <;> omega
    have h5 : (if b5 then 1 else 0) ≤ 1 := by split <;> omega
    have h6 : (if b6 then 1 else 0) ≤ 1 := by split <;> omega
    have h7 : (if b7 then 1 else 0) ≤ 1 := by split <;> omega
    dsimp only [m]
    omega
  refine List.mem_map.mpr ⟨m, List.mem_range.mpr hm_lt, ?_⟩
  have hb0 : m.testBit 0 = b0 := by dsimp only [m]; rw [testBit_zero_add_two_mul]
  have hb1 : m.testBit 1 = b1 := by
    dsimp only [m]; rw [testBit_succ_add_two_mul, testBit_zero_add_two_mul]
  have hb2 : m.testBit 2 = b2 := by
    dsimp only [m]
    rw [testBit_succ_add_two_mul, testBit_succ_add_two_mul, testBit_zero_add_two_mul]
  have hb3 : m.testBit 3 = b3 := by
    dsimp only [m]
    rw [testBit_succ_add_two_mul, testBit_succ_add_two_mul, testBit_succ_add_two_mul,
      testBit_zero_add_two_mul]
  have hb4 : m.testBit 4 = b4 := by
    dsimp only [m]
    rw [testBit_succ_add_two_mul, testBit_succ_add_two_mul, testBit_succ_add_two_mul,
      testBit_succ_add_two_mul, testBit_zero_add_two_mul]
  have hb5 : m.testBit 5 = b5 := by
    dsimp only [m]
    rw [testBit_succ_add_two_mul, testBit_succ_add_two_mul, testBit_succ_add_two_mul,
      testBit_succ_add_two_mul, testBit_succ_add_two_mul, testBit_zero_add_two_mul]
  have hb6 : m.testBit 6 = b6 := by
    dsimp only [m]
    rw [testBit_succ_add_two_mul, testBit_succ_add_two_mul, testBit_succ_add_two_mul,
      testBit_succ_add_two_mul, testBit_succ_add_two_mul, testBit_succ_add_two_mul,
      testBit_zero_add_two_mul]
  have hb7 : m.testBit 7 = b7 := by
    dsimp only [m]
    rw [testBit_succ_add_two_mul, testBit_succ_add_two_mul, testBit_succ_add_two_mul,
      testBit_succ_add_two_mul, testBit_succ_add_two_mul, testBit_succ_add_two_mul,
      testBit_succ_add_two_mul]
    cases b7 <;> rfl
  unfold maskToSet gapSet
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  simp only [b0, b1, b2, b3, b4, b5, b6, b7, decide_eq_true_iff]

/-- For an antitone spectrum `x`, `(gapSet x).length + ties x = 8`. -/
theorem gapSet_length_add_ties {x : Spec} (ho : Antitone x) :
    (gapSet x).length + ties x = 8 := by
  classical
  have pair_sum (a b : ℝ) (hab : b ≤ a) :
      (if b < a then [1] else ([] : List Nat)).length + (if a = b then 1 else 0) = 1 := by
    by_cases he : a = b
    · subst he; simp
    · have hlt : b < a := lt_of_le_of_ne hab (Ne.symm he)
      simp [he, hlt]
  have hlen (k : Nat) (P : Prop) [Decidable P] :
      (if P then [k] else ([] : List Nat)).length = (if P then [1] else ([] : List Nat)).length := by
    split <;> rfl
  rw [ties_eq]
  unfold gapSet tie
  simp only [List.length_append]
  rw [hlen 2, hlen 3, hlen 4, hlen 5, hlen 6, hlen 7, hlen 8]
  have h01 := pair_sum (x 0) (x 1) (ho (by decide : (0 : Fin 9) ≤ 1))
  have h12 := pair_sum (x 1) (x 2) (ho (by decide : (1 : Fin 9) ≤ 2))
  have h23 := pair_sum (x 2) (x 3) (ho (by decide : (2 : Fin 9) ≤ 3))
  have h34 := pair_sum (x 3) (x 4) (ho (by decide : (3 : Fin 9) ≤ 4))
  have h45 := pair_sum (x 4) (x 5) (ho (by decide : (4 : Fin 9) ≤ 5))
  have h56 := pair_sum (x 5) (x 6) (ho (by decide : (5 : Fin 9) ≤ 6))
  have h67 := pair_sum (x 6) (x 7) (ho (by decide : (6 : Fin 9) ≤ 7))
  have h78 := pair_sum (x 7) (x 8) (ho (by decide : (7 : Fin 9) ≤ 8))
  omega

/-- If `x 7 < x 0`, then `gapSet x` is nonempty and cannot be `[8]` alone. -/
theorem gapSet_nonempty_of_lt {x : Spec} (hs : x 7 < x 0) :
    gapSet x ≠ [] ∧ gapSet x ≠ [8] := by
  have hex : ∃ k ∈ ({1, 2, 3, 4, 5, 6, 7} : List Nat), k ∈ gapSet x := by
    by_contra h
    push Not at h
    have hle (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
        (hmem : k ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat)) :
        x ⟨k - 1, by omega⟩ ≤ x ⟨k, by omega⟩ := by
      apply le_of_not_gt
      intro hgt
      exact h k hmem ((mem_gapSet_iff x k).mpr ⟨hk1, by omega, hgt⟩)
    have e1 := hle 1 (by omega) (by omega) (by simp)
    have e2 := hle 2 (by omega) (by omega) (by simp)
    have e3 := hle 3 (by omega) (by omega) (by simp)
    have e4 := hle 4 (by omega) (by omega) (by simp)
    have e5 := hle 5 (by omega) (by omega) (by simp)
    have e6 := hle 6 (by omega) (by omega) (by simp)
    have e7 := hle 7 (by omega) (by omega) (by simp)
    change x 0 ≤ x 1 at e1
    change x 1 ≤ x 2 at e2
    change x 2 ≤ x 3 at e3
    change x 3 ≤ x 4 at e4
    change x 4 ≤ x 5 at e5
    change x 5 ≤ x 6 at e6
    change x 6 ≤ x 7 at e7
    linarith
  obtain ⟨k, hk_list, hk_mem⟩ := hex
  refine ⟨?_, ?_⟩
  · intro hemp; rw [hemp] at hk_mem; cases hk_mem
  · intro h8
    rw [h8, List.mem_singleton] at hk_mem
    subst hk_mem
    exact (by decide : ¬ (8 ∈ ([1, 2, 3, 4, 5, 6, 7] : List Nat))) hk_list

/-- `EdgeFace x` (`x 0 = x 1 ∨ x 6 = x 7 ∨ x 7 = x 8`) implies `gapSet x` omits one of `1, 7, 8`. -/
theorem gapSet_omitsOneOf178 {x : Spec} (he : EdgeFace x) :
    omitsOneOf178 (gapSet x) = true := by
  unfold omitsOneOf178
  rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff]
  rcases he with h1 | h7 | h8
  · left; left
    rw [decide_eq_false_iff_not, mem_gapSet_iff]
    rintro ⟨_, _, hlt⟩
    change x 1 < x 0 at hlt
    linarith
  · left; right
    rw [decide_eq_false_iff_not, mem_gapSet_iff]
    rintro ⟨_, _, hlt⟩
    change x 7 < x 6 at hlt
    linarith
  · right
    rw [decide_eq_false_iff_not, mem_gapSet_iff]
    rintro ⟨_, _, hlt⟩
    change x 8 < x 7 at hlt
    linarith

/-- Every `Residual x` has at least one active Hildebrand pencil (`H x 5 6` or `H x 6 5`). -/
theorem residual_active_or {x : Spec} (hr : Residual x) :
    Active (H x 5 6) ∨ Active (H x 6 5) := by
  obtain ⟨_, _, hrig, h8, hs, _, _⟩ := hr
  by_contra hnone
  push Not at hnone
  obtain ⟨hna, hnb⟩ := hnone
  let v : Spec := fun k => x k - x 0
  have hv_mem : v ∈ directions x := by
    refine ⟨sub_self (x 0), fun hz => (h8.ne' hz).elim, fun i hi => ?_,
      fun u hu => ?_, fun u hu => ?_⟩
    · simp only [gap, v] at hi ⊢; linarith
    · have hu0 : u = 0 := by_contra fun hne => hna ⟨u, hu, hne⟩
      rw [hu0, Matrix.mulVec_zero]
    · have hu0 : u = 0 := by_contra fun hne => hnb ⟨u, hu, hne⟩
      rw [hu0, Matrix.mulVec_zero]
  have hv0 : v = 0 := hrig v hv_mem
  have h7 : v 7 = 0 := congrFun hv0 7
  change x 7 - x 0 = 0 at h7
  linarith

/-- Every antitone `Residual x` produces a `(GapType, gapSet x)` label in `neededLabels`
(specifically in `neededS` when `5 ≤ ties x`, and in `neededD` when `3 ≤ ties x ∧ x 5 ≠ x 6`). -/
theorem residual_gapSet_in_needed {x : Spec} (ho : Antitone x) (hr : Residual x) :
    ((GapType.S, gapSet x) ∈ neededLabels ∧ gapSet x ∈ neededS) ∨
    ((GapType.D, gapSet x) ∈ neededLabels ∧ gapSet x ∈ neededD) := by
  obtain ⟨_, ⟨hedge, _⟩, _, _, hs, _, hbudget⟩ := hr
  have hall : gapSet x ∈ allSubsets := gapSet_mem_allSubsets x
  have hne : (gapSet x).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (gapSet_nonempty_of_lt hs).1
  have homit : omitsOneOf178 (gapSet x) = true := gapSet_omitsOneOf178 hedge
  have h178_false :
      (decide (1 ∈ gapSet x) && decide (7 ∈ gapSet x) && decide (8 ∈ gapSet x)) = false := by
    unfold omitsOneOf178 at homit
    cases h : (decide (1 ∈ gapSet x) && decide (7 ∈ gapSet x) && decide (8 ∈ gapSet x)) <;>
      simp_all
  have hsum := gapSet_length_add_ties ho
  rcases hbudget with hS | ⟨hD, h56, _, _⟩
  · left
    have hlen : (gapSet x).length ≤ 3 := by omega
    have hisS : isTypeS (gapSet x) = true := by
      simp [isTypeS, hne, hlen, homit]
    refine ⟨?_, List.mem_filter.mpr ⟨hall, hisS⟩⟩
    rw [neededLabels, List.mem_flatMap]
    refine ⟨gapSet x, hall, ?_⟩
    simp [hne, h178_false, hlen]
  · right
    have hlen : (gapSet x).length ≤ 5 := by omega
    have hlt56 : x 6 < x 5 := lt_of_le_of_ne (ho (by decide : (5 : Fin 9) ≤ 6)) (Ne.symm h56)
    have h6mem : 6 ∈ gapSet x := (mem_gapSet_iff x 6).mpr ⟨by omega, by omega, hlt56⟩
    have hisD : isTypeD (gapSet x) = true := by
      simp [isTypeD, h6mem, hlen, homit]
    refine ⟨?_, List.mem_filter.mpr ⟨hall, hisD⟩⟩
    rw [neededLabels, List.mem_flatMap]
    refine ⟨gapSet x, hall, ?_⟩
    simp [hne, h178_false, h6mem, hlen]

/-- Complete semantic dispatch of `Residual x`: every antitone `Residual x` falls into one of the
exact verified profile lists together with its required active Hildebrand test(s). -/
inductive CoveredResidual (x : Spec) : Prop
  | firstSixS :
      (false, gapSet x) ∈ FirstSix.Cert.profiles →
      (Active (H x 5 6) ∨ Active (H x 6 5)) →
      CoveredResidual x
  | firstSixD :
      (true, gapSet x) ∈ FirstSix.Cert.profiles →
      Active (H x 5 6) → Active (H x 6 5) →
      CoveredResidual x
  | separateFirstSix :
      gapSet x ∈ separateFirstSixS →
      Active (H x 5 6) → Active (H x 6 5) →
      CoveredResidual x
  | separateSingleton :
      gapSet x ∈ separateSingletonsS →
      gapSet x = [7] →
      Active (H x 5 6) → Active (H x 6 5) →
      CoveredResidual x
  | singleTest7 :
      (gapSet x, 7) ∈ singleProfiles →
      Active (H x 5 6) →
      CoveredResidual x
  | singleTest6 :
      (gapSet x, 6) ∈ singleProfiles →
      Active (H x 6 5) →
      CoveredResidual x
  | doubleCase :
      gapSet x ∈ doubleProfiles →
      Active (H x 5 6) → Active (H x 6 5) →
      CoveredResidual x

private theorem active_both_of_six_not_mem {x : Spec} (ho : Antitone x)
    (hact : Active (H x 5 6) ∨ Active (H x 6 5)) (h6 : 6 ∉ gapSet x) :
    Active (H x 5 6) ∧ Active (H x 6 5) := by
  have heq56 : x 5 = x 6 := by
    apply le_antisymm _ (ho (by decide : (5 : Fin 9) ≤ 6))
    by_contra hnot
    push Not at hnot
    exact h6 ((mem_gapSet_iff x 6).mpr ⟨by omega, by omega, hnot⟩)
  have hH : H x 5 6 = H x 6 5 := by simp [H, heq56]
  rcases hact with ha | hb
  · exact ⟨ha, hH ▸ ha⟩
  · exact ⟨hH.symm ▸ hb, hb⟩

/-- Full `lem:coverage` semantic theorem for `Qutrit.Residual`:
every `x : Spec` with `Antitone x` and `Residual x` satisfies `CoveredResidual x`. -/
theorem lem_coverage_residual {x : Spec} (ho : Antitone x) (hr : Residual x) :
    CoveredResidual x := by
  have hact := residual_active_or hr
  obtain ⟨_, ⟨hedge, _⟩, _, _, hs, _, hbudget⟩ := hr
  have hall : gapSet x ∈ allSubsets := gapSet_mem_allSubsets x
  have ⟨hne_nil, hne_8⟩ := gapSet_nonempty_of_lt hs
  have hne : (gapSet x).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne_nil
  have homit : omitsOneOf178 (gapSet x) = true := gapSet_omitsOneOf178 hedge
  have hsum := gapSet_length_add_ties ho
  rcases hbudget with hS | ⟨hD, h56, ha56, ha65⟩
  · have hlen : (gapSet x).length ≤ 3 := by omega
    have hmemS : gapSet x ∈ neededS :=
      List.mem_filter.mpr ⟨hall, by simp [isTypeS, hne, hlen, homit]⟩
    by_cases hfirst : inFirstSix (gapSet x) = true
    · have hm : gapSet x ∈ neededS.filter inFirstSix :=
        List.mem_filter.mpr ⟨hmemS, hfirst⟩
      have hm' := firstSix_S_partition.mem_iff.mpr hm
      rcases List.mem_append.mp hm' with hcert | hsep
      · obtain ⟨⟨b, G⟩, hbp, hG⟩ := List.mem_map.mp hcert
        obtain ⟨hp_mem, hb_false⟩ := List.mem_filter.mp hbp
        dsimp only at hG
        subst hG
        have hb : b = false := by cases b <;> simp_all
        subst hb
        exact CoveredResidual.firstSixS hp_mem hact
      · have h6not : 6 ∉ gapSet x := by
          simp only [separateFirstSixS, List.mem_cons, List.not_mem_nil, or_false] at hsep
          rcases hsep with h | h | h <;> rw [h] <;> decide
        obtain ⟨ha, hb⟩ := active_both_of_six_not_mem ho hact h6not
        exact CoveredResidual.separateFirstSix hsep ha hb
    · have hmeets : meets78 (gapSet x) = true := by
        unfold inFirstSix meets78 at *
        cases h : (decide (7 ∈ gapSet x) || decide (8 ∈ gapSet x)) <;> simp_all
      by_cases hsing : isSingleton78 (gapSet x) = true
      · have hm : gapSet x ∈ separateSingletonsS :=
          singletons78_S_partition.mem_iff.mp (List.mem_filter.mpr ⟨hmemS, hsing⟩)
        have h7 : gapSet x = [7] := by
          simp only [separateSingletonsS, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h
          · exact h
          · exact (hne_8 h).elim
        have h6not : 6 ∉ gapSet x := by rw [h7]; decide
        obtain ⟨ha, hb⟩ := active_both_of_six_not_mem ho hact h6not
        exact CoveredResidual.separateSingleton hm h7 ha hb
      · have hother : isOtherMeeting78 (gapSet x) = true := by
          unfold isOtherMeeting78
          cases hsing' : isSingleton78 (gapSet x) <;> simp_all
        have hm_other : gapSet x ∈ neededS.filter isOtherMeeting78 :=
          List.mem_filter.mpr ⟨hmemS, hother⟩
        by_cases ha7 : Active (H x 5 6)
        · have hm7 := singleProfiles_test7_partition.mem_iff.mpr hm_other
          obtain ⟨⟨G, t⟩, hgt, rfl⟩ := List.mem_map.mp hm7
          obtain ⟨hmem_sp, ht7⟩ := List.mem_filter.mp hgt
          simp only [beq_iff_eq] at ht7
          subst ht7
          exact CoveredResidual.singleTest7 hmem_sp ha7
        · have ha6 : Active (H x 6 5) := hact.resolve_left ha7
          have h6in : 6 ∈ gapSet x := by
            by_contra h6not
            exact ha7 (active_both_of_six_not_mem ho hact h6not).1
          have hreq : gapSet x ∈ requireTest6 :=
            List.mem_filter.mpr ⟨hmemS, by simp [h6in, hmeets]⟩
          have hextra : gapSet x ∈ extraTest6 :=
            singleProfiles_test6_partition.mem_iff.mpr hreq
          obtain ⟨⟨G, t⟩, hgt, rfl⟩ := List.mem_map.mp hextra
          obtain ⟨hmem_sp, ht6⟩ := List.mem_filter.mp hgt
          simp only [beq_iff_eq] at ht6
          subst ht6
          exact CoveredResidual.singleTest6 hmem_sp ha6
  · have hlen : (gapSet x).length ≤ 5 := by omega
    have hlt56 : x 6 < x 5 := lt_of_le_of_ne (ho (by decide : (5 : Fin 9) ≤ 6)) (Ne.symm h56)
    have h6in : 6 ∈ gapSet x := (mem_gapSet_iff x 6).mpr ⟨by omega, by omega, hlt56⟩
    have hmemD : gapSet x ∈ neededD :=
      List.mem_filter.mpr ⟨hall, by simp [isTypeD, h6in, hlen, homit]⟩
    by_cases hfirst : inFirstSix (gapSet x) = true
    · have hm : gapSet x ∈ neededD.filter inFirstSix :=
        List.mem_filter.mpr ⟨hmemD, hfirst⟩
      have hm' := firstSix_D_partition.mem_iff.mpr hm
      obtain ⟨⟨b, G⟩, hbp, hG⟩ := List.mem_map.mp hm'
      obtain ⟨hp_mem, hb_true⟩ := List.mem_filter.mp hbp
      dsimp only at hG
      subst hG
      subst hb_true
      exact CoveredResidual.firstSixD hp_mem ha56 ha65
    · have hmeets : meets78 (gapSet x) = true := by
        unfold inFirstSix meets78 at *
        cases h : (decide (7 ∈ gapSet x) || decide (8 ∈ gapSet x)) <;> simp_all
      have hm : gapSet x ∈ neededD.filter meets78 :=
        List.mem_filter.mpr ⟨hmemD, hmeets⟩
      exact CoveredResidual.doubleCase (doubleProfiles_partition.mem_iff.mpr hm) ha56 ha65

/-- Immediate corollary for any `Feasible x` with `Residual x`. -/
theorem lem_coverage_feasible_residual {x : Spec} (hx : Feasible x) (hr : Residual x) :
    CoveredResidual x :=
  lem_coverage_residual hx.1 hr

#print axioms foundLabels_perm_neededLabels
#print axioms firstSix_all72_partition
#print axioms singleProfiles_full_partition
#print axioms doubleProfiles_partition
#print axioms residual_gapSet_in_needed
#print axioms lem_coverage_residual
#print axioms lem_coverage_feasible_residual

end Qutrit.CasesCoverage
