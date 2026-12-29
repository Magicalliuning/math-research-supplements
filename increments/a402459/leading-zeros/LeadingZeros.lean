import UpperBound

namespace PrefixSquare

def missing (w : List ℕ) : ℕ := Nat.ofDigits 3 (w.map (fun x => 1-x))

theorem missing_read {w : List ℕ} (hb : ∀ x ∈ w, x ≤ 1) :
    Nat.ofDigits 3 (w.map (·+1))+1+missing w=3^w.length ∧
    ds w.length (missing w) = w.count 0 := by
  induction w with
  | nil => simp [missing]
  | cons d w ih =>
    obtain ⟨he,hd⟩ := ih (fun e h => hb e (by simp [h]))
    have h0 := hb d (by simp)
    have ha : missing (d::w)=1-d+3*missing w := by simp [missing,Nat.ofDigits_cons]
    rw [List.map_cons,Nat.ofDigits_cons,ha,List.length_cons,pow_succ]
    constructor
    · omega
    · rw [ds,Nat.add_mul_div_left _ _ (by decide : 0<3), Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt (by omega : 1-d<3), zero_add, Nat.mod_eq_of_lt (by omega : 1-d<3),hd]
      rcases (by omega : d=0 ∨ d=1) with h|h <;> simp [h,add_comm]

theorem missing_top (v : List ℕ) (b : ℕ) :
    missing (v ++ List.replicate b 1) = missing v := by
  have hh : missing (List.replicate b 1) = 0 := by
    induction b with
    | zero => simp [missing]
    | succ b ih =>
      unfold missing at *
      simp [List.replicate_succ,Nat.ofDigits_cons]
  unfold missing at *
  rw [List.map_append,Nat.ofDigits_append,hh,mul_zero,add_zero]

theorem even_word {n y j w : ℕ} (lo hi : List ℕ)
    (hn : 0<n) (hl : lo.length=n) (hh : hi.length=n)
    (hb : ∀ x ∈ lo++hi, x≤1)
    (hy : Nat.ofDigits 3 ((lo++hi).map (·+1)) = y^2)
    (hsize : (missing hi+1)^(j+2) ≤ (3^n)^(j+1)) (hw : hi.count 0 ≤ w) :
    n ≤ limit j w := by
  have ha := missing_read (w:=lo) (fun x h => hb x (by simp [h]))
  have hc := missing_read (w:=hi) (fun x h => hb x (by simp [h]))
  rw [hl] at ha
  rw [hh] at hc
  have hd := shifted hb
  rw [List.length_append,hl,hh,hy] at hd
  have hs : (3^n)^2 ≤ 2*y^2+1 := by
    have ht := hd.lower
    rw [pow_add,←sq] at ht
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mod_le _ _)) _)
  have he : y^2+1+missing lo+3^n*missing hi=(3^n)^2 := by
    rw [List.map_append,Nat.ofDigits_append,List.length_map,hl] at hy
    linarith only [hy,ha.1,congrArg (fun z => 3^n*z) hc.1]
  exact high_weight hn he hs (by omega) (by omega) (fun i h => hd i (by omega))
    hsize (hc.2.trans_le hw)

/-- Least significant block first. The b copies of 1 are the leading run.
Only zeros in the high half are counted. -/
theorem leading {n y j b w : ℕ} (lo mid : List ℕ)
    (hn : 0<n) (hl : lo.length=n) (hh : mid.length+b=n)
    (hb : ∀ x ∈ lo++(mid++List.replicate b 1), x≤1)
    (hy : Nat.ofDigits 3 ((lo++(mid++List.replicate b 1)).map (·+1)) = y^2)
    (hfrac : n ≤ b*(j+2)) (hw : mid.count 0 ≤ w) : n ≤ limit j w := by
  apply even_word lo (mid++List.replicate b 1) hn hl (by simpa using hh) hb hy _ _
  · rw [missing_top]
    have hd := (missing_read (w:=mid) (fun x h => hb x (by simp [h]))).1
    have hm := Nat.pow_le_pow_left (by omega : missing mid+1≤3^mid.length) (j+2)
    apply hm.trans
    rw [←pow_mul,←pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0<3)
    rw [←hh] at hfrac ⊢
    linarith
  · have hzero (t : ℕ) : (List.replicate t (1:ℕ)).count 0 = 0 := by
      induction t with
      | zero => rfl
      | succ t ih => simp [List.replicate_succ,ih]
    rwa [List.count_append,hzero,add_zero]

end PrefixSquare
