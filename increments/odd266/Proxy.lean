import Reflect
import Bridges

/-!
# A266191. One shifted-copy occurrence can force a whole prefix of another ray

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191 and the halving and fairness
results in lefttosolve2/open-math-agents #344571.

At stage m the departing entry is a(m+1), the pair occupies m+2,m+3,
and the winner is a(m+4). Neither the earlier occurrences of u nor
a counting hypothesis is needed for the finite certificate.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

noncomputable def pair (m : ℕ) := (a (m+2)*a (m+3)).divMaxPow 2
def proxy (n u : ℕ) := (2^(n+1)+1)*u
def Fits (n z : ℕ) := z + 2^n ≤ 2^(n+1)*2^n

lemma strip_pair (m v : ℕ) :
    IsFibbinary (v * a (m+3) * a (m+2)) ↔ IsFibbinary (v * pair m) := by
  let x := a (m+2)*a (m+3)
  have h : v * a (m+3) * a (m+2) = 2^padicValNat 2 x * (v * pair m) := by
    change v * a (m+3) * a (m+2) = 2^padicValNat 2 x * (v * x.divMaxPow 2)
    rw [mul_left_comm, Nat.pow_padicValNat_mul_divMaxPow]
    unfold x;ring
  rw [h, fibbinary_pow_two_mul_iff]

lemma proxy_test {m n u : ℕ} (hs : Fits n (u * pair m))
    (hv : IsFibbinary (proxy n u * a (m+3) * a (m+2))) :
    IsFibbinary (u * a (m+3) * a (m+2)) := by
  rw [strip_pair] at hv ⊢
  rw [proxy,mul_assoc] at hv
  exact reflect hs hv

lemma winner_test {m w : ℕ} (hw : Ray (m+4) w) :
    IsFibbinary (w * a (m+3) * a (m+2)) := by
  obtain ⟨e,he⟩ := hw
  have ht := triple_fibbinary (n := m+1) (by omega)
  rw [he, mul_assoc, mul_assoc] at ht
  rw [mul_assoc]
  exact (fibbinary_pow_two_mul_iff _ _).mp ht

lemma outgoing_test {m w : ℕ} (hm : 1 ≤ m) (hw : Ray (m+1) w) :
    IsFibbinary (w * a (m+3) * a (m+2)) := by
  obtain ⟨e,he⟩ := hw
  have ht := triple_fibbinary hm
  rw [he] at ht
  apply (fibbinary_pow_two_mul_iff e _).mp
  rwa [show 2^e * (w * a (m+3) * a (m+2)) =
    a (m+3)*a (m+2)*(2^e*w) by ring]

lemma cheaper {m x : ℕ} (hx : 0 < x) (hlt : x < a (m+4))
    (hf : IsFibbinary (x * a (m+3) * a (m+2))) : x ∈ terms m := by
  by_contra hm
  have hnext : a (m+4) = next (terms m) := by
    rw [a_eq_next (by omega),Nat.add_sub_cancel]
  rw [hnext] at hlt
  exact hlt.not_ge (Nat.sInf_le (s := {y : ℕ | 0 < y ∧ y ∉ terms m ∧
    IsFibbinary (y * (terms m).getLastD 0 * (terms m).dropLast.getLastD 0)})
    ⟨hx,hm,by rwa [terms_getLastD,terms_dropLast_getLastD]⟩)

/-- The whole prefix precedes this one choice, even when u has never
been assumed to occur. The exponent e of the winning copy also counts. -/
theorem force_prefix {m n u e : ℕ} (hu : 0 < u)
    (hw : a (m+4) = 2^e * proxy n u) (hs : Fits n (u * pair m)) :
    ∀ j : ℕ, j ≤ e+(n+1) → 2^j*u ∈ terms m := by
  have htest := proxy_test hs (winner_test ⟨e,hw⟩)
  intro j hj
  apply cheaper (by positivity)
  · rw [hw,proxy]
    calc
      2^j * u ≤ 2^(e+(n+1))*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
      _ < _ := by rw [pow_add,mul_assoc]; gcongr; omega
  · rw [mul_assoc,mul_assoc]
    rw [mul_assoc] at htest
    exact fibbinary_pow_two_mul j _ htest

/-- A scale-only criterion for full coverage of one ray. -/
theorem all_from_proxies {u : ℕ} (hu : 0 < u)
    (h : ∀ K : ℕ, ∃ n m : ℕ, K ≤ n ∧ Ray (m+4) (proxy n u) ∧ Fits n (u * pair m)) :
    ∀ j : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2^j*u := by
  intro j
  obtain ⟨n,m,hn,⟨e,he⟩,hs⟩ := h j
  obtain ⟨i,hi,_,hval⟩ := mem_terms_iff_exists_a.mp (force_prefix hu he hs j (by omega))
  exact ⟨i,hi,hval⟩

/-- If some positive value is missing, its odd part has a uniform
obstruction at both ends of all sufficiently late adjacent pairs. -/
theorem obstruction {u j : ℕ} (hu : 0 < u)
    (hmiss : ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = 2^j*u) :
    ∃ B : ℕ, ∀ m : ℕ, B ≤ m → ∀ n : ℕ,
      Ray (m+4) (proxy n u) ∨ Ray (m+1) (proxy n u) →
      2^(n+1)*2^n < u * pair m + 2^n := by
  have hnot : ¬ Late u := by
    intro h
    obtain ⟨N,hN⟩ := all_powers_of_cofinally_fibbinary hu h j
    obtain ⟨i,hi,_,he⟩ := mem_terms_iff_exists_a.mp hN
    exact hmiss ⟨i,hi,he⟩
  unfold Late at hnot
  push Not at hnot
  obtain ⟨B,hB⟩ := hnot
  refine ⟨B+1, fun m hm n hr => ?_⟩
  by_contra! hf
  apply hB m (by omega)
  rw [terms_getLastD,terms_dropLast_getLastD]
  apply proxy_test (n := n) hf
  exact hr.elim winner_test (outgoing_test (by omega))

end Odd266.Reflect
