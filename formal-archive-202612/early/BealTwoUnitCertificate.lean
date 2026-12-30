import Mathlib.Data.Nat.Prime.Basic

namespace BealTwoUnitCertificate

/-- Every prime divisor of a 3-full number occurs at least three times. -/
def ThreeFull (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ^ 3 ∣ n

theorem threeFull_pow (a k : ℕ) (hk : 3 ≤ k) : ThreeFull (a ^ k) := by
  intro p hp h
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 3).trans (pow_dvd_pow a hk)

/-- A positive sum `a + b` with an integer certificate `p` for one of its terms. -/
abbrev Row := ℕ × ℕ × ℕ

def check (r : Row) : Bool :=
  let (a, b, p) := r
  let fails (v : ℕ) := decide (p ∣ v ∧ ¬ p ^ 3 ∣ v)
  decide p.Prime && (fails a || fails b || fails (a + b))

theorem sound {rows : List Row} (h : rows.all check = true)
    {a b p : ℕ} (hr : (a, b, p) ∈ rows) :
    ¬ (ThreeFull a ∧ ThreeFull b ∧ ThreeFull (a+b)) := by
  have hit := List.all_eq_true.mp h (a,b,p) hr
  simp [check] at hit
  rintro ⟨ha, hb, hc⟩
  obtain ⟨hp, (⟨hd, hm⟩ | ⟨hd, hm⟩) | ⟨hd, hm⟩⟩ := hit
  · exact hm (ha p hp hd)
  · exact hm (hb p hp hd)
  · exact hm (hc p hp hd)

/-- The support of both bases must fit inside one of the published sets. -/
def Supported (a b : ℕ) : Prop :=
  ∃ S : List ℕ,
    (S = [2,3,5,7,11] ∨ ∃ p : ℕ, p.Prime ∧
      (p ≤ 250 ∧ S = [2,p] ∨ p ≤ 100 ∧ S = [2,3,p] ∨ p ≤ 31 ∧ S = [2,3,5,p])) ∧
    ∀ q : ℕ, q.Prime → q ∣ a ∨ q ∣ b → q ∈ S

def SquareOrCube (w : ℕ) : Prop := ∃ t : ℕ, w = t^2 ∨ w = t^3

def Additive (u v w : ℕ) : Prop := u+v = w ∨ u+w = v ∨ v+w = u

/-- The external coverage assertion for the eight files, stated on positive magnitudes. -/
def Complete (rows : List Row) : Prop :=
  ∀ {u v w : ℕ}, 0 < u → 0 < v → 0 < w → u.Coprime v → Supported u v →
    SquareOrCube w → Additive u v w →
    ∃ a b p : ℕ, (a,b,p) ∈ rows ∧ [a,b,a+b].Perm [u,v,w]

theorem supported_exclusion {rows : List Row} (hh : rows.all check = true)
    (coverage : Complete rows) {a b c i j k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hi : 2 < i) (hj : 2 < j) (hk : 2 < k) (cop : a.Coprime b)
    (hs : Supported a b) (hw : SquareOrCube (c^k)) : ¬ Additive (a^i) (b^j) (c^k) := by
  obtain ⟨S, hS, hpr⟩ := hs
  have hsupport : Supported (a^i) (b^j) := by
    refine ⟨S, hS, fun p hp h => hpr p hp ?_⟩
    exact h.imp hp.dvd_of_dvd_pow hp.dvd_of_dvd_pow
  intro eqn
  obtain ⟨x,y,p,hrow,hperm⟩ := coverage (Nat.pow_pos ha) (Nat.pow_pos hb) (Nat.pow_pos hc)
    ((cop.pow_left i).pow_right j) hsupport hw eqn
  have hfull (t : ℕ) (ht : t ∈ [x,y,x+y]) : ThreeFull t := by
    have h := hperm.mem_iff.mp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact threeFull_pow _ _ hi
    · exact threeFull_pow _ _ hj
    · exact threeFull_pow _ _ hk
  exact sound hh hrow ⟨hfull _ (by simp), hfull _ (by simp), hfull _ (by simp)⟩

/-- Covers both R2.H2 and R2.H3 when one odd term is a square or cube
and the other odd term and the power of two have published support. -/
theorem power_two {rows : List Row} (hh : rows.all check = true) (coverage : Complete rows)
    {b c k y z : ℕ} (ob : b % 2 = 1) (oc : c % 2 = 1)
    (hk : 2 < k) (hy : 2 < y) (hz : 2 < z) (hs : Supported 2 b)
    (hw : SquareOrCube (c ^ z)) : ¬ Additive (2^k) (b^y) (c^z) := by
  apply supported_exclusion hh coverage (by decide) (by omega) (by omega) hk hy hz _ hs hw
  exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)

end BealTwoUnitCertificate
