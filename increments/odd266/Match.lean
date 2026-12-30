import Seam

/-!
# Injecting failures into successes for an unrestricted square

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
F is the no-adjacent-ones predicate of OEIS A003714.
The words below are ordered pairs of blocks (a,b), with a leading.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

def Eligible (D : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 < 2*D ∧ p.2 < 2*D ∧ Odd p.2 ∧ IsFibbinary ((2*D+1)*(p.2+2*D*p.1))

def Pass (D : ℕ) (p : ℕ × ℕ) : Prop := Eligible D p ∧ IsFibbinary (p.2+2*D*p.1)
def Fail (D : ℕ) (p : ℕ × ℕ) : Prop := Eligible D p ∧ ¬ IsFibbinary (p.2+2*D*p.1)

def send (D : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let (a,b) := p
  if a+1 = 2*D then
    if b < D then (if b%8 = 1 then 1 else 0,b) else (D,b-D)
  else (2*(a+1-D),2*(b-D-1)+1)

def recover (D : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let (a,b) := p
  if a = D then (2*D-1,D+b) else
  if a = 1 ∨ (a = 0 ∧ b%8 ≠ 1) then (2*D-1,b) else
    (a/2+D-1,b/2+D+1)

lemma build_pass {D k a b : ℕ} (hd : D = 2^k)
    (hb : b < D) (ho : Odd b) (fb : IsFibbinary b)
    (fa : IsFibbinary a) (hr : b+a < 2*D) (fr : IsFibbinary (b+a))
    (hseam : b+a < D ∨ a%2 = 0) : Pass D (a,b) := by
  have hD : 2*D = 2^(k+1) := by rw [hd,pow_succ']
  have hb' : b < 2^(k+1) := by omega
  have hr' : b+a < 2^(k+1) := by omega
  refine ⟨⟨by dsimp;omega,by dsimp;omega,ho,?_⟩,?_⟩
  · change IsFibbinary ((2*D+1)*(b+2*D*a))
    rw [hD,show (2^(k+1)+1)*(b+2^(k+1)*a) = b+2^(k+1)*(b+a+2^(k+1)*a) by ring]
    exact (blocks _ hb').mpr ⟨fb,(blocks _ hr').mpr ⟨fr,fa,by rwa [← hd]⟩,
      Or.inl (by rwa [← hd])⟩
  · change IsFibbinary (b+2*D*a)
    rw [hD]
    exact (blocks _ hb').mpr ⟨fb,fa,Or.inl (by rwa [← hd])⟩

lemma peel {D k x : ℕ} (hd : D = 2^(k+1)) (h : D ≤ x) (h' : x < 2*D)
    (hf : IsFibbinary x) : IsFibbinary (x-D) ∧ 2*(x-D) < D := by
  have hl : x-D < 2^(k+1) := by omega
  have hx : IsFibbinary ((x-D)+2^(k+1)*1) := by
    rw [← hd,mul_one,Nat.sub_add_cancel h];exact hf
  obtain ⟨hg,_,hs⟩ := (blocks 1 hl).mp hx
  rw [pow_succ] at hd
  exact ⟨hg,by omega⟩

lemma add_one {b : ℕ} (h : b%8 = 1) (hf : IsFibbinary b) : IsFibbinary (b+1) := by
  have hq := ((split_at b 2).mp hf).2.1
  apply (split_at _ 2).mpr
  norm_num at hq ⊢
  rw [show (b+1)%8 = 2 by omega,show (b+1)/8 = b/8 by omega]
  exact ⟨by unfold IsFibbinary;decide,hq,Or.inl (by decide)⟩

lemma edge_row {D k a b : ℕ} (hd : D = 2^(k+2))
    (hl : a+1 = 2*D) (hb : b < 2*D) (ho : Odd b) (hf : IsFibbinary b) :
    Pass D (send D (a,b)) ∧ recover D (send D (a,b)) = (a,b) := by
  have hD : D = 2^k * 4 := by rw [hd,pow_add];rfl
  have hp : 4 ≤ D := by
    have : 0 < 2^k := by positivity
    omega
  have hodd := Nat.odd_iff.mp ho
  by_cases h : b < D
  · by_cases he : b%8 = 1
    · have hz : b+1 < D := by omega
      have hn : send D (a,b) = (1,b) := by simp [send,hl,h,he]
      rw [hn]
      refine ⟨build_pass hd h ho hf one_fib (by omega) (add_one he hf) (.inl hz),?_⟩
      simp [recover,show 1 ≠ D by omega,show 2*D-1 = a by omega]
    · have hn : send D (a,b) = (0,b) := by simp [send,hl,h,he]
      rw [hn]
      refine ⟨build_pass hd h ho hf (by unfold IsFibbinary;decide)
        (by omega) (by simpa using hf) (Or.inl (by omega)),?_⟩
      simp [recover,show 0 ≠ D by omega,show 2*D-1 = a by omega,he]
  · have hn : send D (a,b) = (D,b-D) := by simp [send,hl,h]
    rw [hn]
    obtain ⟨hf',_⟩ := peel hd (by omega) hb hf
    have hfd : IsFibbinary D := by
      rw [hd]
      simpa using fibbinary_pow_two_mul (k+2) 1 one_fib
    refine ⟨build_pass hd (by omega) (Nat.odd_iff.mpr (by omega)) hf' hfd (by omega)
      (by rwa [Nat.sub_add_cancel (by omega)]) (Or.inr (by omega)),?_⟩
    simp [recover,show 2*D-1 = a by omega, Nat.add_sub_of_le (by omega : D ≤ b)]

lemma append_unit {x : ℕ} (hf : IsFibbinary x) (h : x%2 = 0) :
    IsFibbinary (2*x+1) := by
  rw [add_comm]
  exact (low_bit x 1 (by decide)).mpr ⟨hf,Or.inr h⟩

/-- A failed word below the last row has both half-block leading
bits forced. Removing these and the final one leaves a pair x,y
for which x,y,x+y are even and fibbinary. -/
lemma interior {D k a b : ℕ} (hd : D = 2^(k+2)) (ht : a+1 < 2*D)
    (hb : b < 2*D) (ho : Odd b)
    (hf : IsFibbinary ((2*D+1)*(b+2*D*a))) (hf' : ¬ IsFibbinary (b+2*D*a)) :
    Pass D (send D (a,b)) ∧ recover D (send D (a,b)) = (a,b) := by
  have hD : D = 2^k * 4 := by rw [hd,pow_add];rfl
  have hB : 2*D = 2^(k+2+1) := by rw [hd,pow_succ' 2 (k+2)]
  have hb' : b < 2^(k+2+1) := by omega
  have ha' : a < 2^(k+2+1) := by omega
  rw [hB] at hf hf'
  have hlarge : D ≤ b := by
    by_contra! h
    exact hf' ((one_bit hb' ho ha' hf).mpr ⟨by omega,by omega⟩)
  have hc : 2*D ≤ b+a := by
    by_contra! h
    exact hf' ((carry_free hb' ho ha' hf).mpr (by omega))
  obtain ⟨fb,hh,hs⟩ := unpack hb' hf
  rw [← hB] at hh hs
  have hr : b+a-2*D < 2^(k+2+1) := by omega
  rw [show b+a+2*D*a = b+a-2*D + 2*D*(a+1) by rw [mul_add,mul_one];omega] at hh
  rw [hB] at hh hr
  obtain ⟨fr,fa,_⟩ := (blocks (a+1) hr).mp hh
  rw [← hB] at fr
  have hla : D ≤ a+1 := by
    by_contra! h
    have h₁ := leading _ _ (show a+1 < 2^(k+2) by omega) fa
    have h₂ := leading _ _ hb' fb
    omega
  obtain ⟨fx,hx⟩ := peel hd hla ht fa
  obtain ⟨fy₀,hy⟩ := peel hd hlarge hb fb
  let x := a+1-D
  let y := b-D-1
  have hodd := Nat.odd_iff.mp ho
  have h₀ := no_three fy₀
  have hy0 : y%4 = 0 := by unfold y;omega
  have hx0 : x%2 = 0 := by
    rw [mul_assoc] at hs
    unfold x
    omega
  have fy : IsFibbinary y := by
    apply predecessor
    · rw [show y+1 = b-D by unfold y;omega]; exact fy₀
    · omega
  have hr' : IsFibbinary (y+x) := by
    rw [show y+x = b+a-2*D by unfold x y;omega]
    exact fr
  have he : send D (a,b) = (2*x,2*y+1) := by
    simp [send,ht.ne,x,y]
  rw [he]
  have hx' : 2*x < D := hx
  have hy' : 2*y+1 < D := by unfold y;omega
  constructor
  · refine build_pass hd hy' ⟨y,rfl⟩ (append_unit fy (by omega))
      (fibbinary_double fx) (by omega) ?_ (.inr (by omega))
    rw [show 2*y+1+2*x = 2*(y+x)+1 by ring]
    exact append_unit hr' (by omega)
  · have he' : (2*y+1)%8 = 1 := by omega
    simp only [recover]
    split_ifs <;> first | omega | (apply Prod.ext <;> dsimp [x,y] <;> omega)

theorem matching {D k : ℕ} (hd : D = 2^(k+2)) (p : ℕ × ℕ) (h : Fail D p) :
    Pass D (send D p) ∧ recover D (send D p) = p := by
  rcases p with ⟨a,b⟩
  change (a < 2*D ∧ b < 2*D ∧ Odd b ∧ IsFibbinary ((2*D+1)*(b+2*D*a))) ∧
    ¬ IsFibbinary (b+2*D*a) at h
  obtain ⟨⟨ha,hb,ho,hf⟩,hn⟩ := h
  rcases (show a+1 ≤ 2*D by omega).eq_or_lt with he|hl
  · have fb : IsFibbinary b := by
      have hB : 2*D = 2^(k+2+1) := by rw [hd,pow_succ' 2 (k+2)]
      rw [hB] at hf hb
      exact (unpack hb hf).1
    exact edge_row hd he hb ho fb
  · exact interior hd hl hb ho hf hn

end Odd266.Reflect
