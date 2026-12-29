import WideResidue
import Mathlib.Order.Interval.Finset.Fin

/-! Realize the required core weights with fixed degrees. Use initial
segments of three rows of a complete multipartite graph. -/
namespace OMA.S_half_connected_spanning_subgraphs.Multi
open SimpleGraph Finset Colors Stars
open scoped Classical
variable {n a b k : ℕ} {c : Fin n → Fin a}

lemma cutoff (a d : ℕ) (h : d ≤ a) :
    (univ.filter (fun i : Fin a => i.val < d)).card = d := by
  rcases lt_or_eq_of_le h with h|rfl
  · have he : univ.filter (fun i : Fin a => i.val < d) = Iio (⟨d,h⟩ : Fin a) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_Iio]
      rfl
    rw [he,Fin.card_Iio]
  simp

theorem design (h : Wide c b) (m : Fin a → ℕ) (hm : ∀ i, m i ≤ b) :
    ∃ S : Finset (Fin n), S.card = ∑ i, m i ∧
      weight (Setoid.ker c) S + a = ∑ i, (2:ℕ)^(m i) := by
  choose f hf using h.many
  let P := fun i => (univ.filter (fun j : Fin b => j.val < m i)).map (f i)
  let S := univ.biUnion P
  have hs (i : Fin a) (x : Fin n) (hx : x ∈ P i) : c x = i := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    exact hf _ _
  have he (i : Fin a) : (S.filter (fun x => c x=i)).card = m i := by
    have hp : S.filter (fun x => c x=i) = P i := by
      ext x
      constructor
      · intro he
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp he).1
        rwa [← (mem_filter.mp he).2,hs j x hj]
      exact fun hx => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,hs _ _ hx⟩
    rw [hp];unfold P
    exact (card_map _).trans (cutoff _ _ (hm i))
  refine ⟨S,?_,?_⟩
  · exact (card_eq_sum_card_fiberwise (f:=c) (s:=S) (t:=univ) (fun _ _ => mem_univ _)).trans
      (sum_congr rfl (fun i _ => he i))
  rw [add_comm,← collapse]
  exact sum_congr rfl (fun i _ => by rw [he])

def initial (d : ℕ) (i : Fin a) : ℕ := if i.val < d then 1 else 0

lemma initial_sum (a d : ℕ) (h : d ≤ a) : ∑ i : Fin a, initial d i = d := by
  unfold initial
  rw [sum_boole, Nat.cast_id,cutoff a d h]

lemma initial_exp {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (i : Fin a) :
    (2:ℕ)^(initial z i + initial y i + initial x i) =
      1 + initial z i + 2*initial y i + 4*initial x i := by
  unfold initial
  split_ifs <;> first | rfl | omega

theorem three_rows (h : Wide c b) (hb : 3 ≤ b) (d x y : ℕ)
    (hd : d ≤ a) (hm : 3*x+2*y ≤ d) :
    ∃ S : Finset (Fin n), S.card = d ∧ weight (Setoid.ker c) S = d+4*x+y := by
  let Y := x+y
  let Z := d-2*x-y
  have h1 : x ≤ Y := by unfold Y;omega
  have h2 : Y ≤ Z := by unfold Y Z;omega
  have h3 : Z ≤ a := by unfold Z;omega
  obtain ⟨S,hs,hw⟩ := design h (fun i => initial Z i + initial Y i + initial x i)
    (by intro i;unfold initial;split_ifs <;> omega)
  have hY := initial_sum a Y (by omega)
  have hZ := initial_sum a Z h3
  have hX := initial_sum a x (by omega)
  rw [sum_add_distrib,sum_add_distrib,hX,hY,hZ] at hs
  simp only [initial_exp h1 h2,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin,mul_one,hX,hY,hZ] at hw
  refine ⟨S,?_⟩
  unfold Z Y at *
  omega

theorem unit_fan (h : Wide c b) (hb : 3 ≤ b) (d : ℕ) (hd : d ≤ a) (hl : 2 ≤ d) :
    ∃ S : Finset (Fin n), S.card = d ∧ Odd (weight (Setoid.ker c) S) := by
  obtain ⟨S,hs,hw⟩ := three_rows h hb d 0 (1-d%2) hd (by omega)
  exact ⟨S,hs,(Nat.odd_iff.mpr (by omega))⟩

theorem dial_fan (h : Wide c b) (hb : 3 ≤ b) (ha : 16 ≤ a) (w : ℕ) (hw : w<a) :
    ∃ S : Finset (Fin n), S.card = a ∧ weight (Setoid.ker c) S = a+w := by
  have he := three_rows h hb a (w/4) (w%4) le_rfl (by omega)
  rwa [show a+4*(w/4)+w%4=a+w by omega] at he

#print axioms design
#print axioms three_rows
#print axioms unit_fan
#print axioms dial_fan
end OMA.S_half_connected_spanning_subgraphs.Multi
