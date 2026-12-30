import SimplexSites

/-!
# A uniform family of negative tests below d + 1

These tests illustrate the necessity of the count restriction. None
of them is a counterexample in the range of Wang's question.
-/
noncomputable section
namespace Wang.Grid

variable {d R t n : ℕ} {s : Site d}

def smallBox (d t : ℕ) (p : Site d) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Ico (p i) (p i + t)

lemma box_card (p : Site d) : (smallBox d t p).card = t^d := by
  unfold smallBox
  rw [Fintype.card_piFinset]
  have he (i : Fin d) : (Finset.Ico (p i) (p i + t)).card = t := by
    rw [Int.card_Ico]; omega
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma box_control {p x : Site d} (hx : x ∈ smallBox d t p) :
    (∀ i, p i ≤ x i) ∧ ∑ i, x i ≤ (∑ i, p i)+(d:ℤ)*t := by
  have he (j) := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx j)
  refine ⟨fun j => (he j).1,?_⟩
  have hl : ∑ j, x j ≤ ∑ j, (p j+t) := Finset.sum_le_sum fun j _ => (he j).2.le
  rwa [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl

lemma box_hit (hu : Uses (points d R).card (nearLog (points d R)) n s)
    (hn : 0 < n)
    (he : (nearLog (points d R)).card < (points d R).card + t^d)
    (p : Site d) (hp : ∀ i, 0 ≤ p i) (hs : (∑ i, p i) + (d:ℤ)*t ≤ R) :
    ∃ x : Fin n → Site d, (∀ i, x i ∈ nearLog (points d R)) ∧
      (∑ i, x i = s) ∧ ∃ i, x i ∈ smallBox d t p := by
  let B := nearLog (points d R)
  let D := smallBox d t p
  have hd : D ⊆ B := by
    intro z hz
    obtain ⟨hl,hz'⟩ := box_control hz
    exact subset_nearLog _ (mem_points.mpr ⟨fun j => (hp j).trans (hl j),hz'.trans hs⟩)
  have hc : (B \ D).card < (points d R).card := by
    have hh := Finset.card_sdiff_add_card_eq_card hd
    have ht : D.card = t^d := box_card _
    change B.card < _ at he
    omega
  obtain ⟨x,hx,hz,i,hi⟩ := hu.meet hn _ hc
  exact ⟨x,hx,hz,i,Classical.byContradiction fun h => hi (Finset.mem_sdiff.mpr ⟨hx i,h⟩)⟩

lemma all_caps (hu : Uses (points d R).card (nearLog (points d R)) n s)
    (hn : 0 < n) (ht : d*t ≤ R)
    (he : (nearLog (points d R)).card < (points d R).card + t^d) :
    ((d:ℤ)+1-n)*R ≤ (d:ℤ)*(d+1)*t + (2:ℤ)*n*d*(radius d:ℤ) := by
  let L : ℤ := radius d
  have hl (j : Fin d) : (R:ℤ) - d*t ≤ s j + n*L := by
    let p : Site d := fun i => if i = j then (R:ℤ)-d*t else 0
    have hp (i) : 0 ≤ p i := by
      have hh : (d:ℤ)*t ≤ R := by exact_mod_cast ht
      unfold p; split <;> omega
    have hs : (∑ i, p i) + (d:ℤ)*t ≤ R := by simp [p]
    obtain ⟨x,hx,hz,i,hi⟩ := box_hit hu hn he p hp hs
    have h1 : (R:ℤ)-d*t ≤ x i j := by simpa [p] using (box_control hi).1 j
    have h2 (k) : 0 ≤ x k j + L := by
      have h : -L ≤ x k j := (points_bounds (hx k)).1 j
      omega
    have h3 := Finset.single_le_sum (s := Finset.univ) (f := fun k => x k j + L)
      (fun k _ => h2 k) (Finset.mem_univ i)
    rw [Finset.sum_add_distrib,← Finset.sum_apply,hz,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h3
    have hL : 0 ≤ L := Int.natCast_nonneg _
    linarith
  have hlow := Finset.sum_le_sum (s := Finset.univ) fun j _ => hl j
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hlow
  obtain ⟨x,hx,hz,i,hi⟩ := box_hit hu hn he 0 (fun _ => le_rfl) (by
    simpa using (show (d:ℤ)*t ≤ R by exact_mod_cast ht))
  have hsmall : (∑ j, x i j) ≤ (d:ℤ)*t := by simpa using (box_control hi).2
  let F (k : Fin n) : ℤ := (R:ℤ) + d*L - ∑ j, x k j
  have hF (k) : 0 ≤ F k := sub_nonneg.mpr (points_bounds (hx k)).2
  have hhigh := Finset.single_le_sum (s := Finset.univ) (f := F)
    (fun k _ => hF k) (Finset.mem_univ i)
  unfold F at hhigh
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k j => x k j),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hhigh
  simp only [← Finset.sum_apply,hz] at hhigh
  change ((d:ℤ)+1-n)*R ≤ (d:ℤ)*(d+1)*t + (2:ℤ)*n*d*L
  have hL : 0 ≤ (d:ℤ)*L := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  linarith only [hlow,hhigh,hsmall,hL]

def side (d : ℕ) := 4*d*(d+1)
def rim (d : ℕ) := 2*d*radius d
def edge (d : ℕ) := rim d * (side d + rim d + 1)^(d-1) + 1
def reach (d : ℕ) := side d * edge d

lemma edge_small (hd : 0 < d) : (nearLog (points d (reach d))).card <
    (points d (reach d)).card + (edge d)^d := by
  apply lt_of_le_of_lt (points_excess hd _)
  apply Nat.add_lt_add_left
  have hp : 1 ≤ edge d := by unfold edge; omega
  have hbase : reach d + rim d + 1 ≤ (side d + rim d + 1) * edge d := by
    unfold reach
    nlinarith [Nat.mul_le_mul_left (rim d) hp]
  have he : rim d * (side d + rim d + 1)^(d-1) < edge d := Nat.lt_succ_self _
  calc
    _ ≤ rim d * ((side d + rim d + 1) * edge d)^(d-1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = (rim d * (side d + rim d + 1)^(d-1)) * edge d ^ (d-1) := by
      rw [mul_pow,mul_assoc]
    _ < edge d * edge d^(d-1) := Nat.mul_lt_mul_of_pos_right he (pow_pos hp _)
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hd]

theorem below_critical (hn : 0 < n) (hnd : n ≤ d) :
    passed (points d (reach d)) n = false := by
  have hd : 0 < d := hn.trans_le hnd
  have ht : d * edge d ≤ reach d :=
    Nat.mul_le_mul_right _ (by unfold side; nlinarith)
  have hb : rim d ≤ edge d := by
    have hc : 1 ≤ (side d + rim d + 1)^(d-1) := Nat.one_le_pow _ _ (by omega)
    unfold edge
    exact (Nat.le_mul_of_pos_right _ hc).trans (Nat.le_succ _)
  apply Bool.eq_false_of_not_eq_true
  intro hh
  obtain ⟨s,hs⟩ := (passed_iff.mp hh).uses
  have hbad := all_caps hs hn ht (edge_small hd)
  have h1 : (1:ℤ) ≤ (d:ℤ)+1-n := by omega
  have h2 : 2*(d:ℤ)*(radius d:ℤ) ≤ edge d := by exact_mod_cast hb
  have h3 : (n:ℤ) ≤ d := by exact_mod_cast hnd
  have ha := mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg (reach d))
  have hk := mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg n)
  have hj := mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg (edge d))
  have hp : 0 < (d:ℤ) * (edge d:ℤ) := by
    have he : 0 < edge d := Nat.succ_pos _
    positivity
  have hm := mul_pos (show 0 < (d:ℤ) by exact_mod_cast hd) hp
  unfold reach side at hbad ha
  push_cast at hbad ha
  linarith only [hbad,ha,hk,hj,hp,hm]

end Wang.Grid
