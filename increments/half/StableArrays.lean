import AllRestrictions

/-! A common connected core for all sublists. Bound their entire
integer deviations, while the complete list must give equality. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open SimpleGraph Finset Cuts Decompose Stars FairStates Retain Bags
open scoped Classical
variable {n k j N d q : ℕ} {G F : SimpleGraph (Fin N)} {J : Finset (Fin N)} {ε : ℝ}

lemma actually_joined (hg : IsHalfConnected G) (h : pr G (changes J)<1/2) :
    Joined G J := by
  by_contra hn
  have hh : rel G ≤ pr G (changes J) := by
    apply pr_mono
    intro F hf hc
    refine ⟨J,Subset.refl _,?_⟩
    intro he
    apply hn
    have hr : rest F J ≤ rest G J := fun _ _ e => ⟨hf e.1,e.2⟩
    exact fun _ hx _ hy => ((he.mp hc) _ hx _ hy).mono hr
  rw [(half G).mp hg] at hh
  exact (not_le_of_gt h) hh

theorem uniform_rows (h : {N : ℕ | ∃ G : SimpleGraph (Fin N), IsHalfConnected G}.Infinite)
    (hk : 0<k) (d : ℕ) (hε : 0<ε) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (T : Fans n k),
      H.Connected ∧ (∀ i, d < (T i).card) ∧ IsHalfConnected (Stars.attach H T) ∧
      ∀ j (f : Fin j ↪ Fin k), |rel (Stars.attach H (T ∘ f))-1/2| < ε := by
  obtain ⟨N,G,I,hn,hg,hi,hc⟩ := robust h hk d
    (show 0<min ε (1/2:ℝ) from lt_min hε (by norm_num))
  obtain ⟨hs,ht,hd⟩ := hi
  have hj := actually_joined hg (lt_min_iff.mp hc).2
  obtain ⟨e,he⟩ := order_set I ht
  let F := G.comap e
  have hh : ∀ i j, ¬ F.Adj (tip (N-k) k i) (tip (N-k) k j) :=
    fun i j => hs _ (he i) _ (he j)
  let o : Fin (N-k) := ⟨0,by omega⟩
  refine ⟨N-k,Decompose.core F,rows F,?_,?_,?_,?_⟩
  · exact (connected_iff_exists_forall_reachable _).mpr
      ⟨o,fun y => old_reaches e ht he hj _ y⟩
  · intro i
    rw [← degree_tip (Decompose.core F) (rows F) i,reconstruct F hh]
    exact (hd _ (he i)).trans_eq (relabel_degree G e _).symm
  · rw [reconstruct F hh]
    exact (relabel_half G e).mpr hg
  intro j f
  exact (sub_event o G e he hg _ _ (reconstruct F hh) f).trans_lt (lt_min_iff.mp hc).1

lemma integer_error (h : |rel G-1/2| < 1/(2*(q:ℝ))) (hq : 0<q) :
    (q:ℤ) * |2*(connectingCount G:ℤ) - 2^G.edgeSet.ncard| < 2^G.edgeSet.ncard := by
  let a : ℝ := connectingCount G
  let b : ℝ := 2^G.edgeSet.ncard
  have hb : 0 < b := by unfold b;positivity
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  change |a/b-1/2| < 1/(2*(q:ℝ)) at h
  have he : a/b-1/2=(2*a-b)/(2*b) := by field_simp
  rw [he,abs_div,abs_of_pos (show 0<2*b by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)] at h
  have hh : (q:ℝ)*|2*a-b|<b := by linarith
  unfold a b at hh
  exact_mod_cast hh

noncomputable def stateCount (H : SimpleGraph (Fin n)) (T : Fans n j) : ℤ :=
  2^(H.edgeSet.ncard + edges (freq T))

theorem sublist_iff :
    {N : ℕ | ∃ G : SimpleGraph (Fin N), IsHalfConnected G}.Infinite ↔
    ∀ k d q : ℕ, 0<k → 0<q →
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (T : Fans n k),
      H.Connected ∧ (∀ i, d < (T i).card) ∧
      2 * score H (freq T) = stateCount H T ∧
      ∀ j (f : Fin j ↪ Fin k), let V := T ∘ f;
        (q:ℤ) * |2 * score H (freq V) - stateCount H V| < stateCount H V := by
  constructor
  · intro h k d q hk hq
    have he : 0 < 1/(2*(q:ℝ)) := by positivity
    obtain ⟨n,H,T,hc,hd,hg,hf⟩ := uniform_rows h hk d he
    obtain ⟨o⟩ := hc.nonempty
    refine ⟨n,H,T,hc,hd,?_,?_⟩
    · rw [stateCount,← count_value o,← size_value H T]
      unfold IsHalfConnected at hg
      exact_mod_cast hg
    intro j f
    dsimp only [stateCount]
    rw [← count_value o,← size_value]
    exact integer_error (hf j f) hq
  intro h hf
  obtain ⟨b,hb⟩ := hf.bddAbove
  obtain ⟨n,H,T,hc,_,he,_⟩ := h (b+1) 0 1 (Nat.succ_pos b) (by decide)
  obtain ⟨o⟩ := hc.nonempty
  obtain ⟨G,hg⟩ := half_of_bag o H (freq T) (count_freq T) he
  have := hb (show n+(b+1) ∈ {N : ℕ | ∃ F : SimpleGraph (Fin N), IsHalfConnected F}
    from ⟨G,hg⟩)
  omega

#check sublist_iff
#print axioms actually_joined
#print axioms uniform_rows
#print axioms integer_error
#print axioms sublist_iff
end OMA.S_half_connected_spanning_subgraphs.Dom
