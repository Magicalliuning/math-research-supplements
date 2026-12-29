import Growth
/-!
# A sharp order obstruction for the family method

Liuning Peng (Magicalliuning), with OpenAI Codex.
The conclusion is about all rays in a candidate family. It is not a lower
bound for the closest occurrence at the actual A303462 cuts.
-/
namespace Suffix303

theorem iter_inflate {F : (ℕ → ℕ) → Prop} (A : Rays F) (r : ℕ)
    {f : ℕ → ℕ} (hf : F f) :
    ∃ g, F g ∧ ∀ i : ℕ, g (2^r*i+(2^r-1)) = f i := by
  induction r with
  | zero => exact ⟨f,hf,fun i => by simp⟩
  | succ r ih =>
    obtain ⟨h,hh,e⟩ := ih
    obtain ⟨g,hg,d⟩ := A.inflate _ hh
    refine ⟨g,hg,?_⟩
    intro i
    have pos : 0 < 2^r := by positivity
    rw [pow_succ',mul_assoc,
      show 2*(2^r*i)+(2*2^r-1) = 2*(2^r*i+(2^r-1))+1 by omega,d,e]

def Alternates (f : ℕ → ℕ) (s t : ℕ) :=
  ∀ i < t, f (s+i) = (i%2)+1

/-- The inverse image of 1212... of length 2q, sampled every q places for
even q, contains no such word inside the corresponding length-2q² block. -/
theorem separated {q : ℕ} (hq : 0 < q) (even : q%2 = 0)
    {g : ℕ → ℕ} (d : ∀ i < 2*q, g (q*i+(q-1)) = i%2+1)
    {s : ℕ} (hs : s+2*q ≤ 2*q^2) : ¬Alternates g s (2*q) := by
  intro alt
  let i := s/q
  let j := q-1-s%q
  have rem := Nat.mod_lt s hq
  have sub : s%q + q*i = s := Nat.mod_add_div s q
  have jlt : j < q := by unfold j;omega
  have ilt : i+1 < 2*q := by
    by_contra! h
    have mul := Nat.mul_le_mul_left q h
    rw [mul_add,mul_one] at mul
    rw [show q*(2*q) = 2*q^2 by ring] at mul
    omega
  have h0 := alt j (by omega)
  have h1 := alt (j+q) (by omega)
  have a : s+j = q*i+(q-1) := by unfold j;omega
  have b : s+(j+q) = q*(i+1)+(q-1) := by rw [mul_add,mul_one];omega
  rw [a,d i (by omega)] at h0
  rw [b,d (i+1) ilt] at h1
  omega

/-- A uniform bounded-delay certificate using only 'projected' must allow
delay strictly greater than t²/2 − t for alternating targets of length
t = 2^(r+1), r ≥ 1. This applies even to infinite, aperiodic families. -/
theorem family_lower {F : (ℕ → ℕ) → Prop} (A : Rays F)
    (r H : ℕ) (hr : 1 ≤ r)
    (cover : ∀ f, F f → ∃ s ≤ H, Alternates f s (2*2^r)) :
    2*(2^r)^2 < H+2*2^r := by
  obtain ⟨f,hf⟩ := A.nonempty
  obtain ⟨s,_,hs⟩ := cover f hf
  obtain ⟨g,hg,e⟩ := iter_inflate A r (A.shift _ hf s)
  obtain ⟨u,hu,hit⟩ := cover g hg
  have p : 0 < 2^r := by positivity
  have ev : 2^r%2 = 0 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [hn,pow_succ]
    omega
  by_contra! h
  apply separated p ev (g:=g) _ (by omega : u+2*2^r ≤ 2*(2^r)^2) hit
  intro i hi
  rw [e i]
  exact hs i hi
end Suffix303
#print axioms Suffix303.family_lower
