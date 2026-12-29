import BlockRanks

/-!
# Two-digit rank certificates for eventual terminal restrictions
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace Sum301.Transport
open OMA.S_oeis_a301743

def pairs (A : List ℕ) : List ℕ :=
  A.flatMap fun x => A.map fun y => x+10*y

def pairData : List (List ℕ × List ℕ) := [
  ([1, 2, 5],
  [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
   0,0,2,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  ([1, 4, 6],
  [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  ([1, 5, 6],
  [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  ([2, 5, 6],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  ([3, 4, 7],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  ([1, 3, 5, 7],
  [0,0,0,0,0,0,0,0,0,0,0,3,0,2,0,1,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,3,0,2,0,1,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,3,0,2,0,1,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,3,0,2,0,1,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  ([3, 4, 8],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]),
  ([3, 5, 8],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]),
  ([2, 4, 6, 8],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,1,0,2,0,3,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,1,0,2,0,3,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,1,0,2,0,3,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,1,0,2,0,3,0,0,0,0,0,0,0,0,0,0,0]),
  ([4, 7, 8],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,
   0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0])]

def rankAt (r : List ℕ) (x : ℕ) := r.getD x 0

def checkPair (s : List ℕ × List ℕ) : Bool :=
  let S := pairs s.1
  !(s.1.contains 0) && S.all (fun x => S.all (fun y =>
    [0,1].all (fun c =>
      let z := (x+y+c)%100
      !(S.contains z) || decide (rankAt s.2 x < rankAt s.2 z))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checkedPairs : pairData.all checkPair = true := by decide +kernel

theorem pair_row {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {A : List ℕ} (h : A ∈ pairData.map Prod.fst) (N : ℕ) :
    ∃ i ≥ N, a i % 10 ∉ A := by
  obtain ⟨⟨A,r⟩,hr,rfl⟩ := List.mem_map.mp h
  have hv := List.all_eq_true.mp checkedPairs _ hr
  change ∃ i ≥ N, a i%10 ∉ A
  simp only [checkPair,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hv
  apply pair_escape ha (fun d => d ∈ A) (fun z => z ∈ pairs A) _ _ (rankAt r) _ N
  · intro x hx e
    have h0 : 0 ∉ A := by simpa using hv.1
    exact h0 (e ▸ hx)
  · intro x y hx hy
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
  · intro x y c hx hy hc hz
    have mem : c ∈ [0,1] := by simp;omega
    have ht := hv.2 x hx y hy c mem
    change (x+y+c)%100 ∈ pairs A at hz
    simpa [hz] using ht

theorem escape_positive_even {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    ∃ i ≥ N, a i%10 = 0 ∨ a i%2 = 1 := by
  obtain ⟨i,hi,h⟩ := pair_row ha (A:=[2,4,6,8]) (by decide) N
  simp only [List.mem_cons] at h
  exact ⟨i,hi,by omega⟩

theorem escape_small_odd {a : ℕ → ℕ} (ha : IsLexEarliest a) (N : ℕ) :
    ∃ i ≥ N, a i%10 = 9 ∨ a i%2 = 0 := by
  obtain ⟨i,hi,h⟩ := pair_row ha (A:=[1,3,5,7]) (by decide) N
  simp only [List.mem_cons] at h
  exact ⟨i,hi,by omega⟩

end Sum301.Transport
#print axioms Sum301.Transport.split_places
#print axioms Sum301.Transport.tile_eq
#print axioms Sum301.Transport.tile_add
#print axioms Sum301.Transport.no_low_blocks
#print axioms Sum301.Transport.pair_eq
#print axioms Sum301.Transport.pair_escape
#print axioms Sum301.Transport.checkedPairs
#print axioms Sum301.Transport.pair_row
#print axioms Sum301.Transport.escape_positive_even
#print axioms Sum301.Transport.escape_small_odd
