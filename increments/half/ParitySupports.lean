import FanPhases
import FanExcess

/-! The R2 integer array has a signed test on its support. Multiplicities
enter only through the parity of their sum. The test never divides by n!,
which can vanish modulo three. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset Colors Bags Arrays
open scoped Classical
variable {n k l : ℕ}

def avoidsZero (u : Bag n) (c : Fin n → Fin 3) :=
  ∀ T, u T ≠ 0 → color c T ≠ 0

noncomputable def screen (G : SimpleGraph (Fin n)) (u : Bag n) (a : Fin n) :=
  ∑ c : Fin n → Fin 3, if avoidsZero u c then fixLabel a c (weight G c) else 0

theorem screen_freq (G : SimpleGraph (Fin n)) (U : Stars.Fans n k) (a : Fin n) :
    screen G (freq U) a = signed G U a := by
  unfold screen signed
  apply sum_congr rfl
  intro c _
  have hb : avoidsZero (freq U) c ↔ valid c U := allowed_freq U (fun T => color c T ≠ 0)
  simp only [hb]

theorem same_support (G : SimpleGraph (Fin n)) (U : Stars.Fans n k) (V : Stars.Fans n l)
    (h : ∀ T, freq U T≠0 ↔ freq V T≠0) (a : Fin n) :
    (-1:ℤ)^l * normCount (Stars.attach G U) ≡
      (-1:ℤ)^k * normCount (Stars.attach G V) [ZMOD 3] := by
  have he : signed G U a=signed G V a := by
    rw [← screen_freq,← screen_freq]
    unfold screen
    apply sum_congr rfl
    intro c _
    have hb : avoidsZero (freq U) c ↔ avoidsZero (freq V) c :=
      forall_congr' fun T => imp_congr_left (h T)
    simp only [hb]
  refine ((fan_mod G U a).mul_left _).trans (Int.ModEq.trans ?_
    ((fan_mod G V a).symm.mul_left _))
  rw [he,mul_left_comm]

theorem array_check (a : Fin n) (E : Pairs n) (u : Bag n) (he : loopless E)
    (hc : count u=k)
    (hit : 2*test E u=(n.factorial:ℤ)*2^(E.card+edges u)) :
    (-1:ℤ)^k * screen (oldGraph E) u a ≡ -1 [ZMOD 3] ∧
      ∃ c : Fin n → Fin 3, c a=0 ∧ avoidsZero u c := by
  obtain ⟨U,rfl⟩ := realize u hc
  let G := oldGraph E
  have hE : G.edgeSet=(E:Set (Sym2 (Fin n))) := actual he
  have hsize : (Stars.attach G U).edgeSet.ncard=E.card+edges (freq U) := by
    rw [size_value,hE,Set.ncard_coe_finset]
  rw [test_eq G E hE,← count_value a,← hsize,mul_left_comm] at hit
  have hf : (n.factorial:ℤ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hh := mul_left_cancel₀ hf hit
  have hg : IsHalfConnected (Stars.attach G U) := by unfold IsHalfConnected;exact_mod_cast hh
  obtain ⟨c,ha,hv⟩ := valid_witness G U a hg
  rw [screen_freq]
  exact ⟨(fan_mod G U a).symm.trans (half_mod _ hg),
    c,ha,(allowed_freq U (fun T => color c T≠0)).mpr hv⟩

#print axioms screen_freq
#print axioms same_support
#print axioms array_check
end OMA.S_half_connected_spanning_subgraphs.Phase
