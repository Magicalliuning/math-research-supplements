import PowerTable

/-! An integer linear form with a positive remainder. In odd table width
the coefficient of the smaller base has negative sign. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
variable {p q i j l L m k : ℕ}

lemma row_bound (h : l+j ≤ L) (hp : 1≤L) : row j l ≤ L^j := by
  cases j with
  | zero =>
    cases l with
    | zero => simp
    | succ l => simp
  | succ j =>
    rw [row_succ]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (show l+j≤L by omega) _).trans
      (Nat.pow_le_pow_right hp (Nat.le_succ j)))

theorem certificate (hq : p+1=q) (hL : q+1 ≤ L) (h : l+j ≤ L) (i : ℕ) :
    ∃ A : ℤ, ∃ B : ℕ, B ≤ L^(i+j) ∧
      (w p q i j l:ℤ) = q^(l+j)*A + (-(p:ℤ))^i*p^l*B := by
  induction i generalizing j with
  | zero =>
    refine ⟨0,row j l,by rw [zero_add];exact row_bound h (by omega),?_⟩
    simp
  | succ i ih =>
    induction j with
    | zero =>
      refine ⟨row (i+1) l,0,Nat.zero_le _,?_⟩
      simp [other_boundary]
    | succ j ih' =>
      obtain ⟨a,b,hb,e1⟩ := ih' (by omega)
      obtain ⟨c,d,hd,e2⟩ := ih h
      refine ⟨a-p*c,q*b+d,?_,?_⟩
      · have he : i+1+j=i+(j+1) := by omega
        rw [he] at hb
        calc
          _ ≤ q*L^(i+(j+1)) + L^(i+(j+1)) := Nat.add_le_add (Nat.mul_le_mul_left _ hb) hd
          _ = (q+1)*L^(i+(j+1)) := by ring
          _ ≤ L*L^(i+(j+1)) := Nat.mul_le_mul_right _ hL
          _ = L^(i+1+(j+1)) := by rw [← pow_succ',show i+(j+1)+1=i+1+(j+1) by omega]
      have hw : (w p q (i+1) (j+1) l:ℤ) =
          (q:ℤ)*w p q (i+1) j l - p*w p q i (j+1) l :=
        eq_sub_of_add_eq (by exact_mod_cast eliminate hq i j l)
      rw [hw,e1,e2,show l+(j+1)=l+j+1 by omega,pow_succ,pow_succ]
      push_cast
      ring

theorem odd_form (hq : p+1=q) (hL : q+1 ≤ L) (hk : l+(m+1)=k) (hkL : k≤L)
    (hm : Even m) :
    ∃ A : ℤ, ∃ B R : ℕ, B≤L^(2*m+2) ∧ 0<R ∧
      R≤q^l*(k+m).choose (2*m+1) ∧
      (R:ℤ)=(q:ℤ)^k*A-(p:ℤ)^k*B := by
  obtain ⟨A,B,hb,he⟩ := certificate hq hL (show l+(m+1)≤L by omega) (m+1)
  refine ⟨A,B,w p q (m+1) (m+1) l,?_,positive (by omega : 0<q) _ _ _ _,?_,?_⟩
  · rwa [show 2*m+2=m+1+(m+1) by omega]
  · have ht := bound (show p≤q by omega) (m+1) (m+1) l
    rwa [show m+1+(m+1)=2*m+1+1 by omega,row_succ,show l+(2*m+1)=k+m by omega] at ht
  rw [he,hk,pow_succ (-(p:ℤ)),hm.neg_pow]
  have hp : (p:ℤ)^k=p^m*(p:ℤ)*p^l := by
    rw [← pow_succ,← pow_add,show m+1+l=k by omega]
  rw [hp];ring

#print axioms certificate
#print axioms odd_form
end OMA.S_half_connected_spanning_subgraphs.PowerTable
