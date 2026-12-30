import hankel.Exact
import hankel.Certificate

/-! Polynomial entries. In particular there is no inverse spectral moment to supply. -/
noncomputable section
namespace Clone2.Hankel
open Matrix Set Clone2.Physical Clone2.Duality
open Clone2.Duality.Phase (inverse)
variable {s : ℝ}

theorem entry (s : ℝ) (m : ℕ) (d : ℝ) (w : Pt → ℝ) (μ : Law Pt)
    (i j : Fin (m+1)) :
    build s m d w μ i j = (if i.val+j.val = 0 then d else 0) +
      lin (fun x : Pt => w x * (s-x.val)^(i.val+j.val)) μ := by
  simp only [build,Matrix.add_apply,Matrix.smul_apply,rankOne,Matrix.of_apply,
    smul_eq_mul,Matrix.sum_apply,lin,Finsupp.linearCombination_apply,Finsupp.sum,
    powVec,pow_add,mul_assoc]
  simp [Pi.single_apply,ite_and]
  split_ifs <;> rfl

theorem lower_entry (hs : 2 < s) (m : ℕ) (z : Datum Pt) (i j : Fin (m+1)) :
    lower s m z i j = if i.val+j.val = 0 then z.2
      else lin (fun x : Pt => (s-x.val)^(i.val+j.val-1)) z.1 := by
  rw [lower,entry]
  split_ifs with h
  · simp [h]
  rw [zero_add]
  have he : (fun x : Pt => inverse s x * (s-x.val)^(i.val+j.val)) =
      fun x : Pt => (s-x.val)^(i.val+j.val-1) := by
    funext x
    have hp : 0 < s-x.val := sub_pos.mpr (x.property.2.trans_lt hs)
    rw [inverse,show i.val+j.val = (i.val+j.val-1)+1 by omega,pow_succ,Nat.add_sub_cancel]
    field_simp
  rw [he]

def denom (s : ℝ) := (s-2)*(s+1)^2
def loss (x : ℝ) := (2-x)*(1+x)^2
def base (s : ℝ) (n : ℕ) (x : Pt) :=
  (s^2-3+s*x.val+x.val^2-(if n%2 = 1 then loss x.val/(s+2) else 0))/denom s

theorem base_eq (hs : 2 < s) (n : ℕ) (x : Pt) :
    inverse s x + weight s n x = base s n x := by
  have h0 : 0 < s-x.val := sub_pos.mpr (x.property.2.trans_lt hs)
  have h1 : 0 < s-2 := by linarith
  have h2 : 0 < s+1 := by linarith
  have h3 : 0 < s+2 := by linarith
  unfold inverse weight base denom loss Normal.oddFac
  dsimp only
  split_ifs <;> field_simp <;> ring

theorem upper_entry (hs : 2 < s) (n : ℕ) (z : Datum Pt) (i j : Fin (n/2+1)) :
    test s n z i j = if i.val+j.val = 0 then lin (base s n) z.1 - z.2 else
      lin (fun x : Pt => loss x.val * Normal.oddFac (s+2) n (s-x.val) *
        (s-x.val)^(i.val+j.val-1) / denom s) z.1 := by
  rw [test,entry]
  split_ifs with h
  · simp only [h,pow_zero,mul_one,sub_add_eq_add_sub]
    simp only [lin,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,←Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun x _ => by rw [←mul_add,base_eq hs])
  rw [zero_add]
  have he : (fun x : Pt => weight s n x * (s-x.val)^(i.val+j.val)) =
      fun x : Pt => loss x.val * Normal.oddFac (s+2) n (s-x.val) *
        (s-x.val)^(i.val+j.val-1) / denom s := by
    funext x
    have h0 : 0 < s-x.val := sub_pos.mpr (x.property.2.trans_lt hs)
    have h1 : 0 < s-2 := by linarith
    have h2 : 0 < s+1 := by linarith
    rw [show i.val+j.val = (i.val+j.val-1)+1 by omega,pow_succ,Nat.add_sub_cancel]
    unfold weight loss denom
    dsimp only
    field_simp
    ring
  rw [he]

end Clone2.Hankel
