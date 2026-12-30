import Std.Tactic

/-! A finite counting inequality for the six-equal-class case of the tetrahedron
problem. A transversal triple has six orderings. A triple of type iij has
three. Internal triples can occur only in a class with no outgoing arc.
The denominator for independent uniform class labels is 6³ = 216. -/

namespace Erdos712Six

abbrev Label := Fin 6

/-- The rainbow predicate is queried on increasing indices. An arc i → j
means all triples with two vertices in i and one in j are edges. -/
structure Template where
  rainbow : Label → Label → Label → Bool
  arc : Label → Label → Bool
  noFour : ∀ i j k l, i < j → j < k → k < l →
    (rainbow i j k && rainbow i j l && rainbow i k l && rainbow j k l) = false
  noOpposite : ∀ i j, i < j → (arc i j && arc j i) = false
  noFan : ∀ i j k, i < j → j < k →
    (rainbow i j k && ((arc i j && arc i k) || (arc j i && arc j k) ||
      (arc k i && arc k j))) = false

private def sumTriples (f : Label → Label → Label → Nat) : Nat :=
  f 0 1 2 + f 0 1 3 + f 0 1 4 + f 0 1 5 +
  f 0 2 3 + f 0 2 4 + f 0 2 5 + f 0 3 4 +
  f 0 3 5 + f 0 4 5 + f 1 2 3 + f 1 2 4 +
  f 1 2 5 + f 1 3 4 + f 1 3 5 + f 1 4 5 +
  f 2 3 4 + f 2 3 5 + f 2 4 5 + f 3 4 5

private def five (a b c d e : Bool) : Nat :=
  a.toNat + b.toNat + c.toNat + d.toNat + e.toNat

private def silent (a b c d e : Bool) : Nat :=
  (!(a || b || c || d || e)).toNat

private def pairs (a b c d e : Bool) : Nat :=
  (a && b).toNat + (a && c).toNat + (a && d).toNat +
  (a && e).toNat + (b && c).toNat + (b && d).toNat +
  (b && e).toNat + (c && d).toNat + (c && e).toNat +
  (d && e).toNat

private def rows (d : Label → Label → Bool)
    (f : Bool → Bool → Bool → Bool → Bool → Nat) : Nat :=
  f (d 0 1) (d 0 2) (d 0 3) (d 0 4) (d 0 5) +
  f (d 1 0) (d 1 2) (d 1 3) (d 1 4) (d 1 5) +
  f (d 2 0) (d 2 1) (d 2 3) (d 2 4) (d 2 5) +
  f (d 3 0) (d 3 1) (d 3 2) (d 3 4) (d 3 5) +
  f (d 4 0) (d 4 1) (d 4 2) (d 4 3) (d 4 5) +
  f (d 5 0) (d 5 1) (d 5 2) (d 5 3) (d 5 4)

def edges (T : Template) : Nat := sumTriples fun i j k => (T.rainbow i j k).toNat
def arcs (T : Template) : Nat := rows T.arc five
def sinks (T : Template) : Nat := rows T.arc silent

private def forks (T : Template) (i j k : Label) : Nat :=
  (T.arc i j && T.arc i k).toNat + (T.arc j i && T.arc j k).toNat +
    (T.arc k i && T.arc k j).toNat

/-- Five four-sets must each miss a triple. Any missing triple covers only two
of them, so at most seven triples occur on these five labels. -/
private theorem five_bound (abc abd abe acd ace ade bcd bce bde cde : Bool) :
  (abc && abd && acd && bcd) = false →
  (abc && abe && ace && bce) = false →
  (abd && abe && ade && bde) = false →
  (acd && ace && ade && cde) = false →
  (bcd && bce && bde && cde) = false →
  abc.toNat + abd.toNat + abe.toNat + acd.toNat + ace.toNat +
  ade.toNat + bcd.toNat + bce.toNat + bde.toNat + cde.toNat ≤ 7 := by
  decide +revert

private theorem five_labels (T : Template) (a b c d e : Label)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
  (T.rainbow a b c).toNat + (T.rainbow a b d).toNat + (T.rainbow a b e).toNat +
  (T.rainbow a c d).toNat + (T.rainbow a c e).toNat + (T.rainbow a d e).toNat +
  (T.rainbow b c d).toNat + (T.rainbow b c e).toNat + (T.rainbow b d e).toNat +
  (T.rainbow c d e).toNat ≤ 7 := by
  have hac := Fin.lt_trans hab hbc
  have hbd := Fin.lt_trans hbc hcd
  have hce := Fin.lt_trans hcd hde
  apply five_bound
  all_goals apply T.noFour <;> assumption

private theorem sum_six {a b c d e f A B C D E F : Nat}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) (he : e ≤ E) (hf : f ≤ F) :
    a + b + c + d + e + f ≤ A + B + C + D + E + F := by omega

theorem transversal_bound (T : Template) : edges T ≤ 14 := by
  have total := sum_six
    (five_labels T 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide))
    (five_labels T 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide))
    (five_labels T 0 1 3 4 5 (by decide) (by decide) (by decide) (by decide))
    (five_labels T 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide))
    (five_labels T 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide))
    (five_labels T 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide))
  simp only [edges, sumTriples]
  omega

/-- A single triangle can contribute its edge or one outgoing pair. -/
private theorem triple_budget (e ab ba ac ca bc cb : Bool) :
    (ab && ba) = false → (ac && ca) = false → (bc && cb) = false →
    (e && ((ab && ac) || (ba && bc) || (ca && cb))) = false →
    e.toNat + ((ab && ac).toNat + (ba && bc).toNat + (ca && cb).toNat) ≤ 1 := by
  decide +revert

private theorem three_labels (T : Template) (i j k : Label) (hij : i < j) (hjk : j < k) :
    (T.rainbow i j k).toNat + forks T i j k ≤ 1 :=
  triple_budget _ _ _ _ _ _ _ (T.noOpposite i j hij) (T.noOpposite i k (Fin.lt_trans hij hjk))
    (T.noOpposite j k hjk) (T.noFan i j k hij hjk)

private theorem sumTriples_le_twenty (f : Label → Label → Label → Nat)
    (h : ∀ i j k, i < j → j < k → f i j k ≤ 1) : sumTriples f ≤ 20 := by
  apply Nat.le_trans (m := sumTriples (fun _ _ _ => 1)) ?_ (by decide)
  unfold sumTriples
  iterate 19 refine Nat.add_le_add ?_ (h _ _ _ (by decide) (by decide))
  exact h 0 1 2 (by decide) (by decide)

private theorem row_budget (a b c d e : Bool) :
    five a b c d e + silent a b c d e ≤ 1 + pairs a b c d e := by
  decide +revert

private theorem all_rows (d : Label → Label → Bool) :
    rows d five + rows d silent ≤ 6 + rows d pairs := by
  have total := sum_six
    (row_budget (d 0 1) (d 0 2) (d 0 3) (d 0 4) (d 0 5))
    (row_budget (d 1 0) (d 1 2) (d 1 3) (d 1 4) (d 1 5))
    (row_budget (d 2 0) (d 2 1) (d 2 3) (d 2 4) (d 2 5))
    (row_budget (d 3 0) (d 3 1) (d 3 2) (d 3 4) (d 3 5))
    (row_budget (d 4 0) (d 4 1) (d 4 2) (d 4 3) (d 4 5))
    (row_budget (d 5 0) (d 5 1) (d 5 2) (d 5 3) (d 5 4))
  unfold rows
  omega

/-- Charging all noninitial outgoing arcs to distinct missing triples. -/
theorem pattern_bound (T : Template) : edges T + arcs T + sinks T ≤ 26 := by
  have triangleBound := sumTriples_le_twenty _ (three_labels T)
  have rowBound := all_rows T.arc
  let F := sumTriples (forks T)
  have ht : edges T + F ≤ 20 := by
    apply Nat.le_trans _ triangleBound
    apply Nat.le_of_eq
    simp only [edges, F, sumTriples]
    ac_rfl
  have hr : arcs T + sinks T ≤ 6 + F := by
    apply Nat.le_trans rowBound (Nat.le_of_eq _)
    simp only [F, sumTriples, forks, rows, pairs]
    ac_rfl
  omega

/-- Valid for finite equal classes as well as limiting densities. The three
weights count triples of patterns ijk, iij, and iii respectively. -/
theorem weighted_bound (T : Template) (x y z : Nat) (hzy : z ≤ y) (hyx : y ≤ x) :
    edges T * x + arcs T * y + sinks T * z ≤ 14 * x + 12 * y := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hyx
  have h₁ := Nat.mul_le_mul_right t (transversal_bound T)
  have h₂ := Nat.mul_le_mul_right y (pattern_bound T)
  have h₃ := Nat.mul_le_mul_left (sinks T) hzy
  simp only [Nat.add_mul] at h₂
  simp only [Nat.mul_add]
  omega

theorem six_class_bound (T : Template) :
    6 * edges T + 3 * arcs T + sinks T ≤ 120 := by
  have h := weighted_bound T 6 3 1 (by decide) (by decide)
  omega

/-- Turán's cyclic construction after splitting each of its three parts in two. -/
private def part (i : Label) : Nat := i.val / 2
private def follows (a b : Nat) : Bool := (a + 1) % 3 == b
private def cyclicTriple (a b c : Nat) : Bool :=
  ((a != b) && (b != c) && (a != c)) ||
  ((a == b) && follows a c) || ((a == c) && follows a b) || ((b == c) && follows b a)

def cyclic : Template where
  rainbow i j k := cyclicTriple (part i) (part j) (part k)
  arc i j := follows (part i) (part j)
  noFour := by decide
  noOpposite := by decide
  noFan := by decide

theorem sharp : edges cyclic = 14 ∧ arcs cyclic = 12 ∧ sinks cyclic = 0 := by decide

/-- A row of outdegree d uses binom(d,2) of the missing transversal triples.
This second linear bound is tight at outdegrees two and three. -/
private theorem second_row_budget (a b c d e : Bool) :
    2 * five a b c d e + 3 * silent a b c d e ≤ 3 + pairs a b c d e := by
  decide +revert

private theorem edge_pair_bound (T : Template) : edges T + rows T.arc pairs ≤ 20 := by
  apply Nat.le_trans _ (sumTriples_le_twenty _ (three_labels T))
  apply Nat.le_of_eq
  simp only [edges, sumTriples, rows, forks, pairs]
  ac_rfl

theorem second_pattern_bound (T : Template) : edges T + 2 * arcs T + 3 * sinks T ≤ 38 := by
  have pairBound := edge_pair_bound T
  have rowBound := sum_six
    (second_row_budget (T.arc 0 1) (T.arc 0 2) (T.arc 0 3) (T.arc 0 4) (T.arc 0 5))
    (second_row_budget (T.arc 1 0) (T.arc 1 2) (T.arc 1 3) (T.arc 1 4) (T.arc 1 5))
    (second_row_budget (T.arc 2 0) (T.arc 2 1) (T.arc 2 3) (T.arc 2 4) (T.arc 2 5))
    (second_row_budget (T.arc 3 0) (T.arc 3 1) (T.arc 3 2) (T.arc 3 4) (T.arc 3 5))
    (second_row_budget (T.arc 4 0) (T.arc 4 1) (T.arc 4 2) (T.arc 4 3) (T.arc 4 5))
    (second_row_budget (T.arc 5 0) (T.arc 5 1) (T.arc 5 2) (T.arc 5 3) (T.arc 5 4))
  have estimate : 2 * arcs T + 3 * sinks T ≤ 18 + rows T.arc pairs := by
    unfold arcs sinks rows
    omega
  omega

/-- A six-class score within two of the maximum already has the optimal counts. -/
theorem optimal_counts_of_score (T : Template)
    (h : 117 < 6 * edges T + 3 * arcs T + sinks T) :
    edges T = 14 ∧ arcs T = 12 ∧ sinks T = 0 := by
  have he := transversal_bound T
  have h₁ := pattern_bound T
  have h₂ := second_pattern_bound T
  omega

private def oneArcRemoved : Template where
  rainbow := cyclic.rainbow
  arc i j := cyclic.arc i j && !(i == 0 && j == 2)
  noFour := cyclic.noFour
  noOpposite := by decide
  noFan := by decide

/-- The greatest score strictly below 120 is 117, witnessed by erasing a single arc. -/
theorem second_best_score :
    (∃ T : Template, 6 * edges T + 3 * arcs T + sinks T = 117) ∧
    ∀ T : Template, 6 * edges T + 3 * arcs T + sinks T < 120 →
      6 * edges T + 3 * arcs T + sinks T ≤ 117 := by
  constructor
  · exact ⟨oneArcRemoved, by decide⟩
  · intro T h
    by_cases low : 6 * edges T + 3 * arcs T + sinks T ≤ 117
    · exact low
    · obtain ⟨he, ha, hs⟩ := optimal_counts_of_score T (by omega)
      omega

private def irregular (a b c d e : Bool) : Nat := (five a b c d e != 2).toNat

/-- Number of classes whose off-diagonal outdegree differs from two. -/
def irregularRows (T : Template) : Nat := rows T.arc irregular

private theorem row_variance_budget (a b c d e : Bool) :
    3 * five a b c d e + irregular a b c d e ≤ 4 + 2 * pairs a b c d e := by
  decide +revert

/-- Every class in an optimal six-class template has exactly two outgoing arcs. -/
theorem no_irregular_rows_at_maximum (T : Template)
    (h : 117 < 6 * edges T + 3 * arcs T + sinks T) : irregularRows T = 0 := by
  obtain ⟨he, ha, _⟩ := optimal_counts_of_score T h
  have pairBound := edge_pair_bound T
  have linear := sum_six
    (row_variance_budget (T.arc 0 1) (T.arc 0 2) (T.arc 0 3) (T.arc 0 4) (T.arc 0 5))
    (row_variance_budget (T.arc 1 0) (T.arc 1 2) (T.arc 1 3) (T.arc 1 4) (T.arc 1 5))
    (row_variance_budget (T.arc 2 0) (T.arc 2 1) (T.arc 2 3) (T.arc 2 4) (T.arc 2 5))
    (row_variance_budget (T.arc 3 0) (T.arc 3 1) (T.arc 3 2) (T.arc 3 4) (T.arc 3 5))
    (row_variance_budget (T.arc 4 0) (T.arc 4 1) (T.arc 4 2) (T.arc 4 3) (T.arc 4 5))
    (row_variance_budget (T.arc 5 0) (T.arc 5 1) (T.arc 5 2) (T.arc 5 3) (T.arc 5 4))
  have estimate : 3 * arcs T + irregularRows T ≤ 24 + 2 * rows T.arc pairs := by
    simp only [arcs, irregularRows, rows]
    omega
  omega

end Erdos712Six

