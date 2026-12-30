import ThabitOrderGrid

/-! A single gcd certifies the rectangular order test. Products are divided in
halves so large rows can be checked by exact integer arithmetic. -/
namespace ThabitGridProduct
open ThabitLogarithmicEscape (product)
open ThabitOrderGrid (Free spread)

def cell (t v : ℕ) := if t=0 ∧ v=0 then 1 else if t=0 then 9^v-1 else if v=0 then 2^t-1 else
    (2^t*9^v-1)*spread (2^t) (9^v)

def block (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => f start
  | h+1 => block f start h * block f (start+2^h) h

def reduceBlock (M : ℕ) (f : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => f start % M
  | h+1 => (reduceBlock M f start h * reduceBlock M f (start+2^h) h) % M

private theorem divides (f : ℕ → ℕ) {start i h : ℕ} (lo : start ≤ i) (hi : i < start+2^h) : f i ∣ block f start h := by
  induction h generalizing start with
  | zero => have e : i=start := by simp only [pow_zero] at hi; omega
            subst i; exact dvd_refl _
  | succ h ih =>
    rw [pow_succ] at hi
    by_cases left : i < start+2^h
    · exact dvd_mul_of_dvd_left (ih lo left) _
    · exact dvd_mul_of_dvd_right (ih (by omega) (by omega)) _

private theorem congr_blocks {f g : ℕ → ℕ} {M : ℕ} (eq : ∀ i, f i≡g i [MOD M]) (start h : ℕ) :
    reduceBlock M f start h ≡ block g start h [MOD M] := by
  induction h generalizing start with
  | zero => exact (Nat.mod_modEq ..).trans (eq start)
  | succ h ih => exact (Nat.mod_modEq ..).trans ((ih start).mul (ih (start+2^h)))

private def row (L h v : ℕ) := block (fun t => if t ≤ L then cell t v else 1) 0 h

def residue (M L h : ℕ) := reduceBlock M (fun v => if v ≤ L then row L h v else 1) 0 h

theorem free {n M L h : ℕ} (width : L < 2^h) (member : product n ∣ M) (checked : M.Coprime (residue M L h)) : Free n L := by
  let f := fun v => if v ≤ L then row L h v else 1
  have congr := congr_blocks (M:=M) (f:=f) (g:=f) (fun _ => Nat.ModEq.refl _) 0 h
  have c : M.Coprime (block f 0 h) := by
    unfold Nat.Coprime at checked ⊢
    rwa [Nat.gcd_comm M,←congr.gcd_eq,Nat.gcd_comm]
  intro t ht v hv pos
  have dr : row L h v ∣ block f 0 h := by simpa [f,hv] using divides f (start:=0) (h:=h) (Nat.zero_le v) (by omega : v<0+2^h)
  have de : cell t v ∣ row L h v := by simpa only [row,if_pos ht] using divides (fun j => if j≤L then cell j v else 1) (start:=0) (h:=h) (Nat.zero_le t) (by omega : t<0+2^h)
  have ce := (c.of_dvd_left member).of_dvd_right (de.trans dr)
  by_cases t0 : t=0
  · subst t; have vp : v≠0 := by omega
    have vp' := Nat.one_le_pow v 9 (by decide)
    simpa [cell,spread,vp,show 1-9^v=0 by omega] using And.intro ce ce
  by_cases v0 : v=0
  · subst v; have tp := Nat.one_le_pow t 2 (by decide)
    simpa [cell,spread,t0,show 1-2^t=0 by omega] using And.intro ce ce
  simp only [cell,t0,v0,false_and,if_false] at ce
  exact ⟨ce.of_dvd_right (dvd_mul_right ..),ce.of_dvd_right (dvd_mul_left ..)⟩

#print axioms free
end ThabitGridProduct
