import Mono
/-!
# A four-endpoint reduction for bounded walks
Liuning Peng (Magicalliuning), assisted by OpenAI Codex (GPT-6).
-/
noncomputable section
namespace MonoBlocks
open Finset
variable {ι : Type} (f : ℕ → ℤ) (c : ℕ → ι)

lemma near_mean (h a k : ℕ) (x : ℤ) (D : ℕ)
    (hk : 0 < k) (d : |f (a+k*h)-f a| ≤ k)
    (w : ∀ j < k, |win f h (a+j*h) - x| ≤ D) :
    |x| ≤ (D:ℤ)+1 := by
  have t (l : ℕ) (hl : l ≤ k) : |f (a+l*h)-f a-l*x| ≤ (l:ℤ)*D := by
    induction l with
    | zero => simp
    | succ l ih =>
      have h1 := w l hl
      have h2 := ih (by omega)
      unfold win at h1
      rw [Nat.succ_mul,← Nat.add_assoc, Nat.cast_succ,add_mul,add_mul]
      rw [abs_le] at *
      constructor <;> linarith
  have last := t k le_rfl
  rw [abs_le] at d last ⊢
  have pos : (0:ℤ)<k := by exact_mod_cast hk
  constructor
  · apply le_of_mul_le_mul_left _ pos; linarith
  · apply le_of_mul_le_mul_left _ pos; linarith

lemma spacing {K B : ℕ} {v : ι} (slow : Slow f) (drift : Drift f)
    (good : FourEqual f c B) (dense : Dense f c v K) (M : ℕ) :
    ∃ mask : ℕ → Fin (K+1), ∀ p q : ℕ, p ≤ M → q ≤ M → p ≤ q →
        c p = v → c q = v → mask p = mask q →
        |f q-f p| ≤ (diameter K B:ℤ)+1+B := by
  classical
  choose k pos mean using drift
  let L := M + (range (M+1)).sup (fun h => k h * h)
  have lm : M ≤ L := Nat.le_add_right _ _
  obtain ⟨a,ha⟩ := dense L
  have pick_exists (t : ℕ) : ∃ j : Fin (K+1), a ≤ t → t ≤ a+L → c (t+j.val) = v := by
    by_cases e : a ≤ t ∧ t ≤ a+L
    · obtain ⟨j,hj⟩ := (ha t e.1 e.2).2
      exact ⟨j,fun _ _ => hj⟩
    · exact ⟨0,fun u w => (e ⟨u,w⟩).elim⟩
  choose pick hit using pick_exists
  refine ⟨fun t => pick (a+t),fun p q pl ql pq cp cq eq => ?_⟩
  let h := q-p
  have p0 : p+h=q := Nat.add_sub_of_le pq
  let z := a+p+(pick (a+p)).val
  have z0 : a+p+(pick (a+p)).val = z := rfl
  have z1 : a+q+(pick (a+q)).val = z+h := by
    change pick (a+p) = pick (a+q) at eq
    unfold z
    rw [eq]
    omega
  have hp := hit (a+p) (by omega) (by omega)
  have hq := hit (a+q) (by omega) (by omega)
  rw [z0] at hp
  rw [z1] at hq
  have cmp := good v p q z (z+h) cp cq hp hq (by omega)
  change |(f q-f p)-win f h z| ≤ B at cmp
  by_cases short : h ≤ K
  · have b := moved f slow p h
    rw [p0] at b
    have k0 : 1 ≤ Fintype.card (Pair K) := Fintype.card_pos
    have : K ≤ diameter K B := by
      unfold diameter
      exact le_trans (by omega : K ≤ B+4*K+2) (Nat.le_mul_of_pos_left _ k0)
    omega
  have m : M + k h*h ≤ L :=
    Nat.add_le_add_left (le_sup (f:=fun r => k r*r) (mem_range.mpr (by omega : h < M+1))) M
  -- The reference window may start beyond a+M. Provide room for its shift
  -- by applying the estimate first at a+p and comparing to z at distance ≤ K.
  have far : z+h ≤ a+L := by
    have g := Nat.le_mul_of_pos_left h (pos h)
    omega
  have am : |win f h z| ≤ (diameter K B:ℤ)+1 := by
    apply near_mean f h a (k h) _ _ (pos h) (mean h a)
    intro t ht
    have endpt : a+t*h+h ≤ a+L := by
      have g := Nat.mul_le_mul_right h (show t+1 ≤ k h from ht)
      rw [Nat.add_mul, one_mul] at g
      omega
    have az : a ≤ z := by unfold z;omega
    rcases le_total (a+t*h) z with l|l
    · rw [abs_sub_comm]
      exact within f c slow good pick hit (by omega) endpt az far l
    · exact within f c slow good pick hit az far (by omega) endpt l
  rw [abs_le] at cmp am ⊢
  omega

lemma separated {v : ι} {K : ℕ} (d : Dense f c v K) (B : ℕ) :
    ∃ x : ℕ → ℕ, (∀ i, c (x i) = v) ∧
      ∀ i j, i < j → (B:ℤ) < |f (x j)-f (x i)| := by
  choose big hcol hlarge using dense_unbounded f c d
  let x : ℕ → ℕ := Nat.rec (big 0) (fun _ t => big ((f t).natAbs+B+1))
  have step (i : ℕ) : |f (x i)| + (B:ℤ) < |f (x (i+1))| := by
    change _ < |f (big ((f (x i)).natAbs+B+1))|
    have := hlarge ((f (x i)).natAbs+B+1)
    rw [Nat.cast_add, Nat.cast_add,Int.natCast_natAbs] at this
    omega
  have mono : StrictMono (fun i => |f (x i)|) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h := step i
    change |f (x i)| < |f (x (i+1))|
    omega
  refine ⟨x,?_,?_⟩
  · intro i; cases i with
    | zero => exact hcol _
    | succ i => exact hcol _
  · intro i j h
    have hj : |f (x (i+1))| ≤ |f (x j)| := mono.monotone (show i+1 ≤ j from h)
    linarith [step i,abs_sub_abs_le_abs_sub (f (x j)) (f (x i))]

theorem color_test [Fintype ι] (s : Slow f) (d : Drift f) :
    Bounded f ↔ ∃ B, FourEqual f c B := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨4*b,fun _ i j k l _ _ _ _ _ => ?_⟩
    have x := abs_le.mp (h i)
    have y := abs_le.mp (h j)
    have z := abs_le.mp (h k)
    have w := abs_le.mp (h l)
    rw [abs_le]
    omega
  · rintro ⟨B,h⟩
    by_contra nb
    obtain ⟨v,K,hK⟩ := dense_color f c univ (all_high f c s nb)
    obtain ⟨x,hx,sep⟩ := separated f c hK (diameter K B+1+B)
    let M := (range (K+2)).sup x
    obtain ⟨mask,hm⟩ := spacing f c s d h hK M
    let key : Fin (K+2) → Fin (K+1) := fun i => mask (x i.val)
    have inject : Function.Injective key := by
      have cover (i : Fin (K+2)) : x i.val ≤ M := le_sup (f:=x) (mem_range.mpr i.isLt)
      have apart (i j : Fin (K+2)) (l : i < j) (e : key i=key j) : False := by
        have q := sep i.val j.val l
        change mask (x i.val)=mask (x j.val) at e
        push_cast at q
        rcases le_total (x i.val) (x j.val) with h₁|h₁
        · exact q.not_ge (hm _ _ (cover i) (cover j) h₁ (hx _) (hx _) e)
        · rw [abs_sub_comm] at q
          exact q.not_ge (hm _ _ (cover j) (cover i) h₁ (hx _) (hx _) e.symm)
      intro i j e
      rcases lt_trichotomy i j with l|l|l
      · exact (apart i j l e).elim
      · exact l
      · exact (apart j i l e.symm).elim
    have no := Fintype.card_le_of_injective key inject
    simp only [Fintype.card_fin] at no
    omega

end MonoBlocks
end
#print axioms MonoBlocks.color_test
