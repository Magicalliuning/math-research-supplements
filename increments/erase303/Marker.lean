import Growth
/-!
# Placing any decimal block within a quadratic distance of a projected start

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
namespace Suffix303
noncomputable section

def period (b : ℕ) := 2^(2*b+1) - 1

theorem per_val (b : ℕ) : period b + 1 = 2^b * 2^b * 2 := by
  unfold period
  rw [Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide)),pow_succ,two_mul,pow_add]

theorem cycle (b : ℕ) : 2^(2*b+1) ≡ 1 [MOD period b] := by
  conv_lhs => rw [←Nat.sub_add_cancel (Nat.one_le_pow (2*b+1) 2 (by decide) : 1 ≤ 2^(2*b+1))]
  exact (show period b+1 ≡ 1 [MOD period b] from by
    simpa only [mul_one] using (Nat.ModEq.modulus_mul_add (m:=period b) (a:=1) (b:=1)))

theorem disjoint {b u v d : ℕ} (bpos : 0 < b)
    (hu : u < 2^b) (hv : v < 2^b) (hd : 0 < d) (hle : d ≤ b)
    (eq : 2^d * (2^b+u) ≡ 2^b+v [MOD period b]) : False := by
  have p := per_val b
  have hb : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) bpos
  have e1 : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have e2 : 2^d ≤ 2^b := Nat.pow_le_pow_right (by decide) hle
  have h1 : 2^b+v < 2^d * (2^b+u) := by
    have := Nat.mul_le_mul_right (2^b+u) e1
    omega
  have h2 : 2^d * (2^b+u) < period b := by
    have lo := Nat.mul_le_mul_right (2^b+u) e2
    have hi := Nat.mul_le_mul_left (2^b) hu
    nlinarith
  exact h1.ne (eq.eq_of_lt_of_lt h2 (h1.trans h2)).symm

theorem same_tag {b u v d : ℕ} (hb : 0 < b)
    (hu : u < 2^b) (hv : v < 2^b)
    (eq : 2^d * (2^b+u) ≡ 2^b+v [MOD period b]) : u = v := by
  let r := d % (2*b+1)
  have hr : r < 2*b+1 := Nat.mod_lt _ (by omega)
  have er : 2^d ≡ 2^r [MOD period b] := by
    calc
      2^d = 2^(r + (2*b+1)*(d/(2*b+1))) := by rw [show r + _ = d from Nat.mod_add_div _ _]
      _ ≡ 2^r [MOD period b] := by
        rw [pow_add,pow_mul]
        simpa only [one_pow,mul_one] using
          (((cycle b).pow (d/(2*b+1))).mul_left (2^r))
  have e := (er.symm.mul_right (2^b+u)).trans eq
  by_cases hz : r = 0
  · rw [hz,pow_zero,one_mul] at e
    have hb' : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    have p := per_val b
    have := e.eq_of_lt_of_lt (by nlinarith) (by nlinarith)
    omega
  by_cases small : r ≤ b
  · exact False.elim (disjoint hb hu hv (by omega) small e)
  have back := e.symm.mul_left (2^(2*b+1-r))
  rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hr.le] at back
  have t := back.trans ((cycle b).mul_right (2^b+u))
  rw [one_mul] at t
  exact False.elim (disjoint hb hv hu (by omega) (by omega) t)

/-- Distinct indices in the marker interval belong to disjoint doubling orbits. -/
def Label (b n x j : ℕ) : Prop :=
  j < n ∧ ∃ d : ℕ, 2^d * x ≡ 2^b+j [MOD period b]

theorem distinct {b n x u v : ℕ} (hb : 0 < b) (hn : n ≤ 2^b)
    (a : Label b n x u) (c : Label b n x v) : u = v := by
  obtain ⟨hu,i,hi⟩ := a
  obtain ⟨hv,j,hj⟩ := c
  rcases le_total i j with h|h
  · apply same_tag (d:=j-i) hb (hu.trans_le hn) (hv.trans_le hn)
    have e := hi.symm.mul_left (2^(j-i))
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel h] at e
    exact e.trans hj
  · symm
    apply same_tag (d:=i-j) hb (hv.trans_le hn) (hu.trans_le hn)
    have e := hj.symm.mul_left (2^(i-j))
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel h] at e
    exact e.trans hi

theorem label_congr {b n x y : ℕ} (e : x ≡ y [MOD period b]) :
    Label b n x = Label b n y := by
  funext j
  apply propext
  constructor
  · rintro ⟨h,d,hd⟩
    exact ⟨h,d,(e.symm.mul_left _).trans hd⟩
  · rintro ⟨h,d,hd⟩
    exact ⟨h,d,(e.mul_left _).trans hd⟩

theorem label_double (b n x : ℕ) : Label b n (2*x) = Label b n x := by
  funext j
  apply propext
  constructor
  · rintro ⟨h,d,hd⟩
    exact ⟨h,d+1,by rw [pow_succ,mul_assoc];exact hd⟩
  · rintro ⟨h,d,hd⟩
    refine ⟨h,d+2*b,?_⟩
    rw [pow_add,mul_assoc,←mul_assoc (2^(2*b)),←pow_succ]
    simpa only [one_mul] using (((cycle b).mul_right x).mul_left (2^d)).trans
      (by rw [one_mul];exact hd : 2^d*(1*x) ≡ 2^b+j [MOD period b])

open Classical in
def color (f : ℕ → ℕ) (S : ℕ → Prop) : ℕ := if h : ∃ j, S j then f h.choose else 0

theorem marker {b n : ℕ} (hb : 0 < b) (hn : n ≤ 2^b)
    (f : ℕ → ℕ) (hf : ∀ j, f j < 10) :
    ∃ w : ℕ → ℕ, (∀ j, w j < 10) ∧ (∀ j, w (2*j) = w j) ∧
      (∀ x y, x ≡ y [MOD period b] → w x = w y) ∧
      ∀ j < n, w (2^b+j) = f j := by
  refine ⟨fun x => color f (Label b n x),?_,?_,?_,?_⟩
  · intro j
    dsimp only
    unfold color
    split
    · exact hf _
    · decide
  · intro j
    dsimp only
    rw [label_double]
  · intro x y h
    dsimp only
    rw [label_congr h]
  · intro j hj
    dsimp only
    have lab : Label b n (2^b+j) j := ⟨hj,0,by rw [pow_zero,one_mul]⟩
    have ex : ∃ t, Label b n (2^b+j) t := ⟨j,lab⟩
    rw [color,dif_pos ex,distinct hb hn ex.choose_spec lab]
end
end Suffix303
#print axioms Suffix303.marker
