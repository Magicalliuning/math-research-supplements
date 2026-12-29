import ParityPeriod
import UniformReturn

/-! When the period is six, balance on each parity forces the two
extreme classes to have the same parity if any extreme occurs at all.
The allowed distances then occupy only two classes. -/
namespace Tri286.Transport
open Finset Tri286.Pairing Tri286.Offset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

lemma six_thin (x D : ℕ → ℕ) (a : ℕ)
    (ix : Function.Injective x) (iD : Function.Injective D)
    (eq : ∀ i, x i+2*D i=a+6*i) (b c : ℕ)
    (thin : ∀ i, D i%6=b ∨ D i%6=c) : False := by
  let f (i : ℕ) := 2*(D i/6)+(if D i%6=b then 0 else 1)
  have inj : Function.Injective f := by
    intro i j e
    apply iD
    have hi := thin i
    have hj := thin j
    dsimp only [f] at e
    split_ifs at e <;> omega
  have cost (i : ℕ) : x i+6*f i ≤ a+6*i+6 := by
    have := eq i
    dsimp [f]
    split <;> omega
  let n := 2*(a+6)+2
  have h₁ := set_low_Q ((range n).image x) n (by simp [card_image_of_injective _ ix])
  have h₂ := set_low_Q ((range n).image f) n (by simp [card_image_of_injective _ inj])
  rw [sum_image ix.injOn] at h₁
  rw [sum_image inj.injOn] at h₂
  have h := sum_le_sum (s:=range n) (fun i _ => cost i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul] at h
  rw [← mul_sum] at h
  have hn : n=2*(a+6)+2 := rfl
  nlinarith only [h₁,h₂,h,twice_tri_Q n,congrArg (fun t => n*t) hn,show 0<n by omega]

lemma six_classes (a b : ℕ) (h : a%6 ≠ b%6) (same : a%2=b%2) :
    ∃ u v : ℕ, ∀ d : ℕ, d%6≠0 → (d+b)%6≠a%6 → (2*d+b)%6≠a%6 →
       d%6=u ∨ d%6=v := by
  have clean (d : ℕ) (hi : (d+b)%6≠a%6) : d%6 ≠ (a+6-b%6)%6 := by omega
  have two (d : ℕ) (hi : (2*d+b)%6≠a%6) : (2*d)%6 ≠ (a+6-b%6)%6 := by omega
  have e : (a+6-b%6)%6=2 ∨ (a+6-b%6)%6=4 := by omega
  rcases e with e|e
  · exact ⟨3,5,fun d hd h₁ h₂ => by have := clean d h₁;have := two d h₂;omega⟩
  exact ⟨1,3,fun d hd h₁ h₂ => by have := clean d h₁;have := two d h₂;omega⟩

lemma stable_six (P : ℕ → ℕ) (H : ℕ)
    (per : ∀ t ≥ H, ∀ k, P (t+k*6)=P t)
    (a b : ℕ) (ha : H≤a) (hb : a≤b) (hp : a%6=b%6) : P b=P a := by
  have he : a+((b-a)/6)*6=b := by omega
  exact he ▸ per a ha ((b-a)/6)

lemma no_six_extremes {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C H : ℕ)
    (per : ∀ t ≥ H, ∀ k, pair r J C 6 (t+k*6)=pair r J C 6 t)
    (cover : ∀ t ≥ H, src r J C t=mid r J C t+far r J C t)
    (a b : ℕ) (same : a%2=b%2) (ha : H≤a) (hb : H≤b) (top : pair r J C 6 a=2)
    (bot : pair r J C 6 b=0) : False := by
  have ne : a%6≠b%6 := by
    intro e
    rcases le_total a b with le|le
    · have := stable_six _ _ per a b ha le e
      omega
    have := stable_six _ _ per b a hb le e.symm
    omega
  have yfull (z : ℕ) (hz : a≤z) (he : a%6=z%6) :
      far r J C z=1 ∧ mid r J C z=0 := by
    have h := (stable_six _ _ per _ z ha hz he).trans top
    unfold pair at h
    have := src_le r J C (z+6)
    have := src_le r J C z
    have := cover z (by omega)
    omega
  have empty (z : ℕ) (hz : b+6≤z) (he : b%6=z%6) :
      src r J C z=0 ∧ mid r J C z=0 := by
    have h := (stable_six _ _ per _ (z-6) hb (by omega) (by omega)).trans bot
    unfold pair at h
    rw [Nat.sub_add_cancel (by omega : 6≤z)] at h
    have := cover z (by omega)
    omega
  let Q := a+b+6
  let M := (range Q).sup r
  let T := a+6*(2*(M+C)+1)
  have have_pre (k : ℕ) : ∃ i, i+J < r i+C ∧ 2*(r i+C)=T+6*k+2*J+i := by
    have he := (yfull (T+6*k) (by dsimp [T];omega) (by dsimp [T];omega)).1
    unfold far at he
    split at he
    · assumption
    omega
  choose x hx using have_pre
  let D (k : ℕ) := r (x k)+C-(x k+J)
  have eq (k : ℕ) : x k+2*D k=T+6*k := by
    have := hx k
    dsimp [D]
    omega
  have xi : Function.Injective x := by
    intro i j e
    have u := (hx i).2
    rw [e] at u
    have := (hx j).2
    omega
  have di : Function.Injective D := by
    intro i j e
    have := (hx i).1
    have := (hx j).1
    dsimp [D] at e
    exact xi (projection_inj_Y r hr _ _ (Or.inl (by omega)))
  obtain ⟨u,w,thin⟩ := six_classes a b ne same
  apply six_thin x D T xi di eq u w
  intro k
  have large : Q ≤ x k := by
    by_contra! e
    have le : r (x k) ≤ M := le_sup (f:=r) (mem_range.mpr e)
    have := (hx k).2
    dsimp [T] at this
    omega
  have bound : a+b+6 ≤ x k := large
  have xmark : src r J C (x k)=1 := if_pos (hx k).1
  have mmark : mid r J C (x k+D k)=1 := by
    apply if_pos
    exact ⟨x k,(hx k).1,by have := (hx k).1;dsimp [D];omega⟩
  have res : (x k+2*D k)%6=a%6 := by rw [eq];dsimp [T];omega
  apply thin
  · intro h
    have := (yfull (x k+D k) (by omega) (by omega)).2
    omega
  · intro h
    have := (empty (x k+D k) (by omega) (by omega)).2
    omega
  intro h
  have := (empty (x k) (by omega) (by omega)).1
  omega

theorem six_pair {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C : ℕ) (miss : ∀ x, r x+C ≠ x+J) (other : ∀ x, r x+(C+6) ≠ x+J) :
    ∃ H, ∀ x ≥ H, pair r J C 6 x=1 := by
  obtain ⟨H,per,cover,mean⟩ := phase_period hr J C 6 (by decide) (by decide) miss other
  refine ⟨H,fun x hx => ?_⟩
  by_contra e
  let P := pair r J C 6
  have bound (i : ℕ) : retainPhase (x%2) P i ≤ 2 := by
    unfold retainPhase
    split
    · exact Nat.add_le_add (src_le r J C (i+6)) (far_le r J C i)
    omega
  have bad : retainPhase (x%2) P x ≠ 1 := by simpa [retainPhase,P] using e
  obtain ⟨⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩ := extremes _ _ 6 (by decide) bound (mean (x%2)) x hx bad
  unfold retainPhase at h₁ h₂
  split at h₁
  · split at h₂
    · exact no_six_extremes hr J C H per cover a b (by omega) ha hb h₁ h₂
    omega
  omega

variable {v : ℕ} {r : ℕ → ℕ}

theorem no_pair_through_six (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d : ℕ) (hd : 0<d ∧ d≤6)
    (miss : ∀ i, r i+C ≠ i+J) (other : ∀ i, r i+(C+d) ≠ i+J) :
    ∃ H : ℕ, ∀ x ≥ H, r x < x → x+d ≤ r (x+d) := by
  have tail : ∃ H, ∀ x ≥ H, pair r J C d x=1 := by
    by_cases e : d=6
    · subst d
      exact six_pair hr J C miss other
    exact by
      by_cases h : d=5
      · subst d;exact five_pair hr J C miss other
      exact four_pair hr J C d (by omega) miss other
  obtain ⟨H,h⟩ := tail
  obtain ⟨A,agree⟩ := align hr J C
  obtain ⟨B,b⟩ := exact_tail_Y r hr J C miss
  refine ⟨H+A+B,fun x hx h₀ => ?_⟩
  have u : src r J C x=0 := (agree x (by omega)).1.trans (if_neg (by omega))
  have e : src r J C x=mid r J C x+far r J C x := b x (by omega)
  have eq := h x (by omega)
  unfold pair at eq
  rw [(agree (x+d) (by omega)).1] at eq
  have : src r 0 0 (x+d)=1 := by omega
  unfold src at this
  split at this <;> omega

/-- A single criterion for any spacing, formulated on the fixed sign word.
The third sign is not needed at distances through six. -/
theorem sign_test_six (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (c : ℤ) (d : ℕ) (hd : 0<d)
    (recurs : ∀ H : ℕ, ∃ x ≥ H, r x < x ∧ r (x+d) < x+d ∧
      (d≤6 ∨ ∃ k : ℕ, x+k*d < r (x+k*d))) :
    (∃ n : ℕ, |c| ≤ n ∧ V n c=v) ∨ (∃ n : ℕ, |c+d| ≤ n ∧ V n (c+d)=v) := by
  by_contra no
  let J := (-c).toNat
  let C := c.toNat
  have miss (x : ℕ) : r x+C ≠ x+J := by
    intro he
    exact no (Or.inl (occurs_at_Y r hr c x (by dsimp [J,C] at he;omega)))
  have other (x : ℕ) : r x+(C+d) ≠ x+J := by
    intro he
    exact no (Or.inr (occurs_at_Y r hr (c+d) x (by dsimp [J,C] at he;omega)))
  by_cases hs : d≤6
  · obtain ⟨H,h⟩ := no_pair_through_six hr J C d ⟨hd,hs⟩ miss other
    obtain ⟨x,hx,h₁,h₂,_⟩ := recurs H
    exact (h x hx h₁).not_gt h₂
  obtain ⟨H,h⟩ := persistent_pair hr J C d hd miss other
  obtain ⟨x,hx,h₁,h₂,hl⟩ := recurs H
  obtain ⟨k,hk⟩ := hl.resolve_left hs
  exact (h x hx h₁ h₂ k).not_gt hk

end Tri286.Transport
