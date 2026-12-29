import Tight
import Support
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave
open Wave.Edge Wave.Witness Wave.Mom Wave.SOS
noncomputable section

/-- All normalised supporting witnesses on these rays are partial transposes
    of rank-one states. This describes equality at the exact dual bound. -/
def PureDual (W : Op) : Prop :=
  ∃ v : Vec, star v ⬝ᵥ v = 1 ∧ W = rowPT (ket v)
def Rigid (k : ℕ) (t : ℝ) : Prop :=
  ∀ W Q : Op, Normal W → Proj k Q → 1+t⁻¹ ≤ (W*Q).trace.re → PureDual W

theorem pure_at_one {W U : Op} {e : Nine ≃ Idx} {s : Idx → ℝ}
    (hw : Normal W) (hs : Sorted (rowPT W) U e s) (hl : 1 ≤ s (e 0)) : PureDual W := by
  let v := colV U (e 0)
  have hv : star v ⬝ᵥ v=1 := unit_col hs.un _
  have hev : rowPT W *ᵥ v = (s (e 0):ℂ) • v := by rw [hs.out]; exact model_eigen hs.un _ _
  refine ⟨v,hv,?_⟩
  rw [← pure_forced (normal_pt hw) hv hev hl,pt_involutive]

theorem extremal_pair {p : ℕ} {r : ℝ} (hp : p ≤ 9) (hr : 0<r) (hs : AllSep p r)
    {W Q : Op} (hw : Normal W) (hq : Proj (9-p) Q)
    (ht : 1+r⁻¹ ≤ (W*Q).trace.re) : MaxPair (9-p) W Q :=
  ⟨hw,hq,fun _ _ ha hb => (sep_upper hp hr hs ha hb).trans ht⟩

theorem rigid_sound4 (h : Complete 5 sectors4) : Rigid 5 t4 := by
  intro W Q hw hq ht
  have hm : MaxPair 5 W Q := extremal_pair (by decide) (by linarith [t4_pos]) (sound4 h) hw hq ht
  obtain ⟨_,_,_,P,_,hm',hc,_,he⟩ := sort_pair (Or.inr rfl) hm
  obtain ⟨U,e,s,hs⟩ := sorted_exists (normal_pt hw).1.1
  have hh := ht.trans he
  have hy := strict4.trans_le hh
  obtain ⟨A,B,a,ha,hb,heq,hd⟩ := standardize hm' hc hs hy
  apply pure_at_one hw hs
  by_contra! hl
  have h' : 178077/100000 ≤ (W*P).trace.re := by simpa [price,cash] using hy.le
  have H : Req R4 (purity A) (s (e 0)) := by rw [hd]; exact req4 hm' hs h'
  exact forbid_equal h (by decide +kernel) upper4 ha hb (hh.trans_eq heq.symm) hl (hits4 H hl)

theorem rigid_sound5 (h : Complete 4 sectors5) : Rigid 4 t5 := by
  intro W Q hw hq ht
  have hm : MaxPair 4 W Q := extremal_pair (by decide) (by linarith [t5_pos]) (sound5 h) hw hq ht
  obtain ⟨_,_,_,P,_,hm',hc,_,he⟩ := sort_pair (Or.inl rfl) hm
  obtain ⟨U,e,s,hs⟩ := sorted_exists (normal_pt hw).1.1
  have hh := ht.trans he
  have hy := strict5.trans_le hh
  obtain ⟨A,B,a,ha,hb,heq,hd⟩ := standardize hm' hc hs hy
  apply pure_at_one hw hs
  by_contra! hl
  have h' : 317/200 ≤ (W*P).trace.re := by norm_num [price,cash] at hy; exact hy.le
  have H : Req R5 (purity A) (s (e 0)) := by rw [hd]; exact req5 hm' hs h'
  exact forbid_equal h (by decide +kernel) upper5 ha hb (hh.trans_eq heq.symm) hl (hits5 H hl)
end
end Wave
#print axioms Wave.rigid_sound4
#print axioms Wave.rigid_sound5
