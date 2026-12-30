import SlackReach

open V13.Orbit
noncomputable section
namespace V13.Separation
variable {n : ℕ} {Y : Fin (n+1) → E} {ε : ℝ}

theorem parents (h : ordered Y ε) (nn : 0 ≤ ε) :
    ∃ p : Fin (n+1) → Fin (n+1), p 0 = 0 ∧ (∀ i, i ≠ 0 → p i < i) ∧
      ∀ i, weakEdge (Y (p i)) (Y i) ε := by
  have each (i) : ∃ j, (i=0 → j=0) ∧ (i ≠ 0 → j < i) ∧ weakEdge (Y j) (Y i) ε := by
    by_cases z : i=0
    · exact ⟨i,fun _ => z,fun hz => False.elim (hz z),sameStep _ nn⟩
    obtain ⟨j,lt,e⟩ := h i z
    exact ⟨j,fun a => False.elim (z a),fun _ => lt,e⟩
  choose p h0 h1 h2 using each
  exact ⟨p,h0 0 rfl,h1,h2⟩

theorem backThree {p : Fin (n+1) → Fin (n+1)}
    (moves : ∀ i, weakEdge (Y (p i)) (Y i) ε) (i) :
    walk3 (Y (p (p (p i)))) (Y i) ε :=
  ⟨_,_,moves _,moves _,moves _⟩

theorem directThree {R T : E} (w : walk3 R T ε) :
    -inner ℝ R T ≤ ‖R‖^2/4 + 7/2*ε := by
  obtain ⟨A,B,h,e,s⟩ := w
  have u := sq_nonneg ‖(R-A)+(2:ℝ) • T‖
  have v := sq_nonneg ‖(2:ℝ) • B-A-(2:ℝ) • T‖
  rw [← real_inner_self_eq_norm_sq] at u v
  simp only [inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm R A,real_inner_comm R T,real_inner_comm A T,real_inner_comm A B,
    real_inner_comm B T] at u v
  norm_num [norm_smul] at u v
  rw [weakEdge,real_inner_comm R A] at h
  rw [weakEdge,real_inner_comm A B] at e
  rw [weakEdge,real_inner_comm B T] at s
  linarith only [h,e,s,u,v]

theorem noFourSample {Y : Fin 4 → E} {d : ℝ} (nn : 0 ≤ d) (small : d < 1/54)
    (h : Sample Y d) : False := by
  obtain ⟨p,z,lt,move⟩ := parents h.tree (by positivity)
  have dec (i) : (p i).val ≤ i.val-1 := by
    by_cases e : i=0
    · rw [e,z];decide
    exact Nat.le_sub_one_of_lt (lt i e)
  obtain ⟨j,low⟩ := h.low (Y 0) 0
  have endAt : p (p (p j)) = 0 := by
    have a := dec j
    have b := dec (p j)
    have c := dec (p (p j))
    apply Fin.ext
    change (p (p (p j))).val = 0
    omega
  have q := backThree move j
  rw [endAt] at q
  have pos := sq_pos_of_pos (norm_pos_iff.mpr h.nz)
  rw [real_inner_self_eq_norm_sq] at low
  linarith only [low,directThree q,mul_lt_mul_of_pos_right small pos]

theorem five {ι : Type} [Fintype ι] {v : ι → E} {r : ι}
    (h : Shape v) (mono : monoAt (hull v) (v r)) :
    ∃ f : Fin 5 → ι, f 0 = r ∧ grows (spoke v) f (1/55*‖spoke v r‖) ∧
      ∀ i j, i ≠ j → 1/55 * ‖spoke v r‖ < ‖v (f i)-v (f j)‖ := by
  obtain ⟨f,g,_,a,b⟩ := separated (m:=3) (δ:=1/55) h mono (by norm_num)
    (fun _ => noFourSample (by norm_num) (by norm_num))
  exact ⟨f,g,a,b⟩

end V13.Separation
#print axioms V13.Separation.directThree
#print axioms V13.Separation.noFourSample
#print axioms V13.Separation.five
