import InsidePrice
import CrossThreshold

/-! The number of edges on the larger side of a spanning complete
bipartite graph constrains its size in every exact half host. -/
namespace OMA.S_half_connected_spanning_subgraphs.Lift
open SimpleGraph Finset Tune Frontier Clone PowerTable Stars Real
open scoped Classical
variable {r t n d : ℕ} {G : SimpleGraph (Fin (r+t))} {H : SimpleGraph (Fin n)}
variable {U : Finset (Fin n)} {x : Fin n}

def exterior (r t : ℕ) := univ.map (tip r t)

lemma old_free (j : Fin r) : old r t j∉exterior r t := by
  intro h
  obtain ⟨i,_,he⟩ := mem_map.mp h
  exact Stars.apart j i he.symm

lemma cross_degree (hd : denseSide (r:=r) (t:=t) G) (i : Fin (r+t))
    (hi : i∈exterior r t) : out G (exterior r t) i=r := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  have he : G.neighborFinset (tip r t j) \ exterior r t=univ.map (old r t) := by
    ext u
    rw [mem_sdiff,mem_neighborFinset]
    obtain ⟨v|v,rfl⟩ := (finSumFinEquiv (m:=r) (n:=t)).surjective u
    · exact iff_of_true ⟨(hd v j).symm,old_free v⟩ (mem_map.mpr ⟨v,mem_univ _,rfl⟩)
    refine iff_of_false (fun h => h.2 (mem_map.mpr ⟨v,mem_univ _,rfl⟩)) ?_
    intro h
    obtain ⟨w,_,hw⟩ := mem_map.mp h
    exact Stars.apart w v hw
  rw [out,he,card_map,card_univ,Fintype.card_fin]

lemma uniform_price (hh : IsHalfConnected H) (hx : x∉U) (hd : 1≤d)
    (he : ∀ i∈U, out H U i=d) :
    (1/2:ℝ) ≤ keep d ^ (U.card-(interior H U).edgeSet.ncard) := by
  have hp := half_price (d:=d) hh hx (fun i hi => (he i hi).ge)
  have hv : baseline H U=keep d^U.card := by
    unfold baseline
    rw [prod_congr rfl (fun i hi => congrArg keep (he i hi)),prod_const]
  rw [hv] at hp
  rcases le_or_gt (interior H U).edgeSet.ncard U.card with h|h
  · apply le_of_mul_le_mul_right _ (pow_pos (Frontier.positive hd) (interior H U).edgeSet.ncard)
    rw [← pow_add,Nat.sub_add_cancel h]
    linarith
  rw [Nat.sub_eq_zero_of_le h.le,pow_zero];norm_num

noncomputable def internal (r t : ℕ) (G : SimpleGraph (Fin (r+t))) :=
  (interior G (exterior r t)).edgeSet.ncard

theorem bracket (hr : 4≤r) (ht : r≤t)
    (hd : denseSide (r:=r) (t:=t) G) (hg : IsHalfConnected G) :
    keep r^t < 1/2 ∧ 1/2 ≤ keep r^(t-internal r t G) := by
  refine ⟨cross_threshold hr ht hd hg,?_⟩
  have hh := uniform_price hg (old_free (t:=t) ⟨0,by omega⟩) (by omega : 1≤r) (cross_degree hd)
  have he : (exterior r t).card=t := by rw [exterior,card_map,card_univ,Fintype.card_fin]
  rw [he] at hh
  exact hh

theorem bracket_integer (hr : 4≤r) (ht : r≤t)
    (hd : denseSide (r:=r) (t:=t) G) (hg : IsHalfConnected G) :
    2*(2^r-1)^t < (2^r)^t ∧
    (2^r)^(t-internal r t G) ≤ 2*(2^r-1)^(t-internal r t G) := by
  refine ⟨cross_integer hr ht hd hg,?_⟩
  have h := (bracket hr ht hd hg).2
  have hp : 2^r-1+1=2^r := Nat.sub_add_cancel (Nat.two_pow_pos _)
  rw [as_ratio hp,div_pow,div_le_div_iff₀ (by norm_num) (by positivity),
    one_mul,mul_comm _ (2:ℝ)] at h
  exact_mod_cast h

theorem bracket_real (hr : 4≤r) (ht : r≤t)
    (hd : denseSide (r:=r) (t:=t) G) (hg : IsHalfConnected G) :
    ((2:ℝ)^r-1)*log 2 < t ∧ (t:ℝ) ≤ 2^r*log 2+internal r t G := by
  refine ⟨cross_log hr ht hd hg,?_⟩
  let j := t-internal r t G
  have hp := Frontier.positive (show 1≤r by omega)
  have h1 := log_le_log (by norm_num) (bracket hr ht hd hg).2
  rw [log_div one_ne_zero (by norm_num),log_one,log_pow] at h1
  have h2 := log_le_sub_one_of_pos hp
  have h3 : (j:ℝ)*step r ≤ log 2 := by
    change 0-log 2 ≤ (j:ℝ)*log (keep r) at h1
    have h4 : log (keep r) ≤ -step r := by unfold keep at *;linarith only [h2]
    linarith only [h1,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg j)]
  rw [step,one_div_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity)] at h3
  have hh : (t:ℝ) ≤ j+ (internal r t G:ℝ) := by
    exact_mod_cast (show t≤j+internal r t G by unfold j;omega)
  linarith

#print axioms cross_degree
#print axioms uniform_price
#print axioms bracket_integer
#print axioms bracket_real
end OMA.S_half_connected_spanning_subgraphs.Lift
