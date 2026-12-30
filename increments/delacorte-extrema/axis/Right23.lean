import Right47
import R23away
import R23at18
import R23at63
import R23at20
namespace DelacorteRadialBound.Eight

theorem avoid {i s : Fin 64} (ne : i ≠ s) :
    ([s.val] : List ℕ).contains i.val = false := by
  simp only [List.contains_cons,List.contains_nil,Bool.or_false,beq_eq_false_iff_ne]
  exact fun e => ne (Fin.ext e)

theorem right_restrict (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7)
    (d : q 35=56) (e : q 23=57) (f : q 11=23 ∨ q 11=47) (g : q 41=62)
    (ex : 550468 < objective q) :
    q 11 = 23 ∧ q 53 = 1 ∧ q 17 = 47 ∧ q 62 = 6 ∧ (q 19 = 58 ∨ q 19 = 61) := by
  have ne : ¬ siteScore (physical q) ≤ 137617 := fun p => ex.not_ge (cap q p)
  have h := f.resolve_right fun u => ex.not_ge (right47 q a b c d e u g)
  have u : q 53 = 1 := by
    by_contra z
    have err := avoid z
    rw [← indexed] at err
    exact ne ((Pack.R23away.cap (physical q) (placed a) (placed b) (placed c)
      (placed d) (placed e) (placed h) (placed g) err).trans (by decide))
  have v : q 17 = 47 := by
    by_contra z
    have err := avoid z
    rw [← indexed] at err
    exact ne ((Pack.R23at18.cap (physical q) (placed a) (placed b) (placed c)
      (placed d) (placed e) (placed h) (placed g) (placed u) err).trans (by decide))
  have w : q 62 = 6 := by
    by_contra z
    have err := avoid z
    rw [← indexed] at err
    exact ne (Pack.R23at63.cap (physical q) (placed a) (placed b) (placed c)
      (placed d) (placed e) (placed h) (placed g) (placed u) (placed v) err)
  refine ⟨h,u,v,w,?_⟩
  by_contra! z
  have err : ([58,61] : List ℕ).contains (q 19).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 58 → i ≠ 61 →
      ([58,61] : List ℕ).contains i.val = false) _ z.1 z.2
  rw [← indexed] at err
  exact ne ((Pack.R23at20.cap (physical q) (placed a) (placed b) (placed c)
      (placed d) (placed e) (placed h) (placed g) (placed u) (placed v) (placed w) err).trans
      (by decide))
end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.right_restrict
#print axioms DelacorteRadialBound.Eight.right_restrict
