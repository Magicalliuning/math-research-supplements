import Split
import Mathlib.Data.Nat.Digits.Lemmas

namespace TernaryGap

theorem square_input {x y L t : ℕ} {D p : ℤ} (hl : 3*t≤L)
    (hs : 2*y^2+1=2*x^2+3^L) (hh : Near y t D p) :
    ∃ q : ℤ, 2*D^2*((x^2:ℕ):ℤ)=2*p^2+D^2+2*((3:ℤ)^t)^3*q := by
  obtain ⟨j,hj⟩ := hh.2.2
  obtain ⟨d,hd⟩ := hh.1.even
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hl
  have hL : (3:ℤ)^L=((3:ℤ)^t)^3*3^a := by rw [ha,pow_add,mul_comm 3 t,pow_mul]
  have he : 2*(y:ℤ)^2+1=2*(x:ℤ)^2+3^L := by exact_mod_cast hs
  rw [hL] at he
  refine ⟨j*(D*y+p)-2*d^2*3^a,?_⟩
  push_cast
  rw [hd] at hj ⊢
  linear_combination 2*(2*d*y+p)*hj-(2*d)^2*he

theorem classify {x y L t : ℕ} {D p : ℤ} (ht : 0<t) (hl : 3*t≤L)
    (hs : 2*y^2+1=2*x^2+3^L) (h : Clean (3*t) (x^2))
    (hh : Near y t D p) :
    ∃ A B C Q : ℕ, Block t A ∧ Block t B ∧ Block t C ∧
      x^2=A+3^t*B+(3^t)^2*C+(3^t)^3*Q ∧ Profile t A B C D p := by
  obtain ⟨A,B,C,Q,ha,hb,hc,hx⟩ := three_parts h
  refine ⟨A,B,C,Q,ha,hb,hc,hx,?_⟩
  have h3 : 3∣A := by
    have hd : 3∣x^2 := (by decide : 3∣9).trans (bottom (by omega : 0<L) hs)
    have hp : 3∣3^t := dvd_pow_self 3 ht.ne'
    have h1 := dvd_mul_of_dvd_left hp B
    have h2 := dvd_mul_of_dvd_left (dvd_pow hp (by decide : 2≠0)) C
    have h4 := dvd_mul_of_dvd_left (dvd_pow hp (by decide : 3≠0)) Q
    omega
  obtain ⟨q,he⟩ := square_input hl hs hh
  rw [hx] at he
  push_cast at he
  obtain ⟨hd,hp,_⟩ := hh
  rcases hd with rfl|rfl
  · let z : ℤ := B-2*(C:ℤ)+3^t*C+((3:ℤ)^t-1)^2*Q-q
    apply profile_of_carry (z:=z) (c:=(A:ℤ)+C-2*B+3^t*z) ht ha hb hc h3
      (Or.inl ⟨rfl,rfl⟩) hp _ rfl
    left
    refine ⟨rfl,?_⟩
    unfold z
    linear_combination -he
  · obtain ⟨V,hv,hV⟩ := complement_block hb
    have hV' : 2*((B:ℤ)+V)+1=(3:ℤ)^t := by exact_mod_cast hV
    let z : ℤ := B+2*(C:ℤ)+3^t*C+((3:ℤ)^t+1)^2*Q-q+1
    apply profile_of_carry (z:=z) (c:=(A:ℤ)+C-2*V+3^t*z) ht ha hv hc h3
      (Or.inr ⟨rfl,hV⟩) hp _ rfl
    right
    refine ⟨rfl,?_⟩
    unfold z
    linear_combination -he+((3:ℤ)^t+2*((3:ℤ)^t)^2)*hV'

theorem word_profile {w : List ℕ} {x y t : ℕ} {D p : ℤ}
    (hb : ∀ d ∈ w, d ≤ 1)
    (hx : Nat.ofDigits 3 w=x^2) (hy : Nat.ofDigits 3 (w.map (·+1))=y^2)
    (ht : 0<t) (hl : 3*t≤w.length) (hn : Near y t D p) :
    ∃ A B C Q : ℕ, Block t A ∧ Block t B ∧ Block t C ∧
      Nat.ofDigits 3 w=A+3^t*B+(3^t)^2*C+(3^t)^3*Q ∧ Profile t A B C D p := by
  have aux (v : List ℕ) (h : ∀ d ∈ v, d≤1) :
      Clean v.length (Nat.ofDigits 3 v) ∧
      2*Nat.ofDigits 3 (v.map (· + 1))+1=2*Nat.ofDigits 3 v+3^v.length := by
    induction v with
    | nil => simp [Clean,Nat.ofDigits]
    | cons d v ih =>
      obtain ⟨hd,he⟩ := ih (fun e he => h e (by simp [he]))
      have h0 := h d (by simp)
      rw [List.length_cons,List.map_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
      constructor
      · intro i hi
        cases i with
        | zero =>
          simp only [pow_zero,Nat.div_one]
          omega
        | succ i =>
          rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<3),
            Nat.div_eq_of_lt (by omega : d<3),zero_add]
          exact hd i (by omega)
      · omega
  have h := aux w hb
  rw [hx,hy] at h
  rw [hx]
  exact classify ht hl h.2 (fun i hi => h.1 i (by omega)) hn

end TernaryGap
