import FanDesign
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-! Vary only one neighborhood of a fixed cardinality to prescribe all
s binary digits just above the chromatic lower bound. -/
namespace OMA.S_half_connected_spanning_subgraphs.Multi
open SimpleGraph Finset Colors Stars
open scoped Classical
variable {n a b s k : ℕ} {c : Fin n → Fin a}

lemma odd_multiplier {m : ℕ} (ha : a=2^s) (hm : m.Coprime 2) (z : ℤ) :
    ∃ w : ℕ, w<a ∧ (m:ℤ) * ((a:ℤ)+w) ≡ z [ZMOD (a:ℤ)] := by
  have hp : 0 < a := ha.symm ▸ Nat.two_pow_pos s
  have hc : m.Coprime a := by rw [ha];exact hm.pow_right s
  obtain ⟨y,hy⟩ := Int.mod_coprime hc
  obtain ⟨w,hw,he⟩ := Int.existsUnique_equiv_nat (y*z) (show (0:ℤ) < a by omega)
  refine ⟨w,by omega,?_⟩
  have hh : (a:ℤ)+w ≡ y*z [ZMOD (a:ℤ)] := Int.add_modEq_left.trans he
  apply (hh.mul_left m).trans
  rw [← mul_assoc]
  simpa only [one_mul] using hy.mul_right z

lemma digits {P : ℕ} (ha : a=2^s) (hP : P.Coprime 2) (z : ℤ) :
    ∃ w : ℕ, w<a ∧
      (-1:ℤ)^(a-1) * (a-1).factorial * (((a:ℤ)+w)*P) ≡
        (2:ℤ)^(a-1-s) * z [ZMOD (2:ℤ)^(a-1)] := by
  have hp := Nat.two_pow_pos s
  have hb : a-1 = cost (a-1)+s := cost_peak (by omega)
  let v := cost (a-1)
  obtain ⟨u,hu⟩ := cost_dvd (a-1)
  have ho : u.Coprime 2 := Nat.coprime_two_right.mpr (by
    rw [Nat.odd_iff]
    by_contra h
    have ht : 2 ∣ u := by omega
    apply cost_not (a-1)
    rw [pow_succ,hu]
    exact mul_dvd_mul (dvd_refl _) ht)
  let e := (-1:ℤ)^(a-1)
  obtain ⟨w,hw,he⟩ := odd_multiplier ha (ho.mul_left hP) (e*z)
  refine ⟨w,hw,?_⟩
  have hee : e*e=1 := by
    unfold e
    rw [← mul_pow,show (-1:ℤ)*(-1)=1 by rfl,one_pow]
  have hh := he.mul_left e
  rw [← mul_assoc e e z,hee,one_mul] at hh
  have hd := Int.ModEq.mul_left' (c:=(2:ℤ)^v) hh
  have hmod : (2:ℤ)^v * a = 2^(a-1) := by
    rw [ha, Nat.cast_pow, Nat.cast_ofNat,← pow_add]
    congr 1
    unfold v
    omega
  rw [hmod] at hd
  rw [show a-1-s=v by unfold v;omega,hu]
  push_cast at hd ⊢
  convert hd using 1
  unfold v e
  ring

def extend (T : Fans n k) (D : Finset (Fin n)) : Fans n (k+1) :=
  Fin.cons D T

theorem free_last (r : Fin n) (h : Wide c b) (ha : a=2^s) (hs : 4≤s) (hb : 2*s ≤ b)
    (T : Fans n k) (ho : ∀ i, Odd (weight (Setoid.ker c) (T i))) (z : ℤ) :
    ∃ D : Finset (Fin n), D.card=a ∧
      (connectingCount (Stars.attach (graph c) (extend T D)):ℤ) ≡
        (2:ℤ)^(a-1-s) * z [ZMOD (2:ℤ)^(a-1)] := by
  have hP : (∏ i, weight (Setoid.ker c) (T i)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr (fun i _ => Nat.coprime_two_right.mpr (ho i))
  obtain ⟨w,hw,he⟩ := digits ha hP z
  have ha16 : 16 ≤ a := by rw [ha]; exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
  obtain ⟨D,hd,hD⟩ := dial_fan h (by omega) ha16 w hw
  refine ⟨D,hd,(core_residue r h ha (by omega) hb _).trans ?_⟩
  rw [Fin.prod_univ_succ]
  simpa only [extend,Fin.cons_zero,Fin.cons_succ,hD,Nat.cast_add,Nat.cast_prod] using he

theorem prescribe (r : Fin n) (h : Wide c b) (ha : a=2^s) (hs : 4≤s) (hb : 2*s ≤ b)
    (d : Fin k → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ a) :
    ∃ T : Fans n k, (∀ i, (T i).card=d i) ∧
      ∀ z : ℤ, ∃ D : Finset (Fin n), D.card=a ∧
        (connectingCount (Stars.attach (graph c) (extend T D)):ℤ) ≡
          (2:ℤ)^(a-1-s) * z [ZMOD (2:ℤ)^(a-1)] := by
  choose T ht ho using fun i => unit_fan h (by omega) (d i) (hd i).2 (hd i).1
  exact ⟨T,ht,free_last r h ha hs hb T ho⟩

def grid (a b : ℕ) (x : Fin (a*b)) : Fin a := (finProdFinEquiv.symm x).1

theorem grid_wide (a b : ℕ) : Wide (grid a b) b := by
  constructor
  intro i
  let f : Fin b ↪ Fin (a*b) := ⟨fun j => finProdFinEquiv (i,j),fun _ _ h =>
    (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩
  exact ⟨f,fun j => congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))⟩

theorem grid_prescribe (ha : a=2^s) (hs : 4≤s) (hb : 2*s ≤ b)
    (d : Fin k → ℕ) (hd : ∀ i, 2 ≤ d i ∧ d i ≤ a) :
    ∃ T : Fans (a*b) k, (∀ i, (T i).card=d i) ∧
      ∀ z : ℤ, ∃ D : Finset (Fin (a*b)), D.card=a ∧
        (connectingCount (Stars.attach (graph (grid a b)) (extend T D)):ℤ) ≡
          (2:ℤ)^(a-1-s) * z [ZMOD (2:ℤ)^(a-1)] := by
  have h0 := Nat.mul_pos (show 0<a by rw [ha];exact Nat.two_pow_pos _) (show 0<b by omega)
  exact prescribe ⟨0,h0⟩ (grid_wide a b) ha hs hb d hd

theorem same_edges (G : SimpleGraph (Fin n)) (T : Fans n k) {D E : Finset (Fin n)}
    (hd : D.card=E.card) :
    (Stars.attach G (extend T D)).edgeSet.ncard =
      (Stars.attach G (extend T E)).edgeSet.ncard := by
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
  dsimp only
  rw [total,total,Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [extend,Fin.cons_zero,Fin.cons_succ,hd]

#print axioms grid_wide
#print axioms grid_prescribe
#print axioms same_edges
#print axioms digits
#print axioms free_last
#print axioms prescribe
end OMA.S_half_connected_spanning_subgraphs.Multi
