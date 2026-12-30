import TwoStarts

open V13.Orbit
noncomputable section
namespace V13.Separation

theorem noFiveSample {Y : Fin 5 → E} {δ : ℝ} (nn : 0 ≤ δ) (small : δ ≤ 1/215)
    (s : Sample Y δ) : False := by
  obtain ⟨p,h0,down,h⟩ := parents s.tree (by positivity)
  have dec (i) : (p i).val ≤ i.val-1 := by
    by_cases e : i=0
    · rw [e,h0];decide
    exact Nat.le_sub_one_of_lt (down i e)
  have h1 : p 1 = 0 := Fin.ext (Nat.eq_zero_of_le_zero (dec 1))
  have e := h 1
  rw [h1] at e
  obtain ⟨j,a,b⟩ := escapeSlack s.nz s.low nn small (s.rad 1) e
  have endAt : p (p (p j)) = 0 ∨ p (p (p j)) = 1 := by
    have d1 := dec j
    have d2 := dec (p j)
    have d3 := dec (p (p j))
    rw [Fin.ext_iff,Fin.ext_iff]
    change (p (p (p j))).val = 0 ∨ (p (p (p j))).val = 1
    omega
  have w := backThree h j
  rcases endAt with z|z
  · exact a (z ▸ w)
  exact b (z ▸ w)

theorem six {ι : Type} [Fintype ι] {v : ι → E} {r : ι}
    (h : Shape v) (mono : monoAt (hull v) (v r)) :
    ∃ f : Fin 6 → ι, f 0 = r ∧ grows (spoke v) f (1/215*‖spoke v r‖) ∧
      ∀ i j, i ≠ j → 1/215 * ‖spoke v r‖ < ‖v (f i)-v (f j)‖ := by
  obtain ⟨f,g,_,a,b⟩ := separated (m:=4) (δ:=1/215) h mono (by norm_num)
    (fun _ => noFiveSample (by norm_num) (by norm_num))
  exact ⟨f,g,a,b⟩

end V13.Separation

#print axioms V13.Separation.noFiveSample
#print axioms V13.Separation.six
