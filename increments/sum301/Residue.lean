import Mathlib.Tactic

namespace Sum301

def Spaced (x : ℕ) : Prop := x % 10 = 0 ∨ x % 100 < 10

theorem spaced_mod (x : ℕ) : Spaced (x % 100) ↔ Spaced x := by
  unfold Spaced
  rw [Nat.mod_mod_of_dvd x (show 10 ∣ 100 by decide),Nat.mod_mod]

theorem carry_free {x y : ℕ} (hx : x % 10 ≠ 0)
    (gx : Spaced x) (gy : Spaced y) (gz : Spaced (x+y))
    (gw : Spaced (y+(x+y))) :
    (x+y) % 10 ≠ 0 ∧ (x+y) % 100 = x % 100 + y % 100 := by
  have small : ∀ i j : Fin 100,
      i.val%10 ≠ 0 → (i.val%10=0 ∨ i.val<10) → (j.val%10=0 ∨ j.val<10) →
      ((i.val+j.val)%100%10=0 ∨ (i.val+j.val)%100%100<10) →
      ((j.val+(i.val+j.val)%100)%100%10=0 ∨ (j.val+(i.val+j.val)%100)%100%100<10) →
      (i.val+j.val)%100%10 ≠ 0 ∧ (i.val+j.val)%100=i.val+j.val := by
    intro i j h ne hj hz hw
    have hi : i.val < 10 := ne.resolve_left h
    have il : 0 < i.val := Nat.pos_of_ne_zero (fun he => h (by rw [he]))
    have hm : j.val < 10 := by
      by_contra! hl
      have hm := hj.resolve_right (by omega)
      have hlt : i.val+j.val < 100 := by have := j.isLt;omega
      rw [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hlt] at hz
      omega
    have hlt : i.val+j.val < 100 := by omega
    rw [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hlt] at hz
    have h10 : i.val+j.val < 10 := by
      by_contra! hhi
      have he : i.val+j.val = 10 := by omega
      rw [he] at hw
      have lt : j.val+10<100 := by omega
      rw [show 10%100=10 by decide,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt] at hw
      omega
    rw [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt h10]
    exact ⟨by omega,rfl⟩
  have hu : x%100%10=x%10 := Nat.mod_mod_of_dvd x (by decide)
  have hv : y%100%10=y%10 := Nat.mod_mod_of_dvd y (by decide)
  have ez := Nat.add_mod x y 100
  have ew := Nat.add_mod y (x+y) 100
  have hz := (spaced_mod _).2 gz
  have hw := (spaced_mod _).2 gw
  rw [ez] at hz
  rw [ew,ez] at hw
  have all := small ⟨x%100,Nat.mod_lt _ (by decide)⟩ ⟨y%100,Nat.mod_lt _ (by decide)⟩
    (by dsimp only;rw [hu];exact hx) (by dsimp only;rw [hu];exact gx) (by dsimp only;rw [hv];exact gy) hz hw
  rw [←Nat.mod_mod_of_dvd (x+y) (show 10 ∣ 100 by decide),ez]
  exact all

theorem no_spaced_tail (f : ℕ → ℕ)
    (law : ∀ i, f (i+2) = f i + f (i+1))
    (space : ∀ i, Spaced (f i)) : f 0 % 10 = 0 := by
  by_contra hx
  have step (i : ℕ) (hi : f i % 10 ≠ 0) :
      f (i+2)%10 ≠ 0 ∧ f (i+2)%100 = f i%100 + f (i+1)%100 := by
    rw [law i]
    exact carry_free hi (space i) (space (i+1)) (by rw [←law];exact space _)
      (by rw [←law, ←law (i+1)];exact space _)
  have grow (i : ℕ) (hi : f i%10 ≠ 0) :
      f (i+4)%10 ≠ 0 ∧ f i%100 < f (i+4)%100 := by
    obtain ⟨h,g⟩ := step i hi
    obtain ⟨h',g'⟩ := step (i+2) h
    refine ⟨h',?_⟩
    rw [g',g]
    have nz : f (i+2)%100 ≠ 0 := by
      intro hz
      exact h (by rw [← Nat.mod_mod_of_dvd (f (i+2)) (show 10 ∣ 100 by decide),hz])
    by_cases h1 : f (i+1)%100 = 0
    · have h3 : f (i+3)%100 ≠ 0 := by
        rw [law (i+1),Nat.add_mod,h1,Nat.zero_add,Nat.mod_mod]
        exact nz
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h3))
    · exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h1)) (Nat.le_add_right _ _)
  have inc (j : ℕ) : f (4*j)%10 ≠ 0 ∧ j ≤ f (4*j)%100 := by
    induction j with
    | zero => exact ⟨hx,Nat.zero_le _⟩
    | succ j ih =>
      rw [Nat.mul_succ]
      have next := grow _ ih.1
      exact ⟨next.1,Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih.2 next.2)⟩
  exact (Nat.mod_lt _ (by decide : 0 < 100)).not_ge (inc 100).2

end Sum301
