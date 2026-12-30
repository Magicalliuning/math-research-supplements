import LooseCompletion

/-! Exact binomial averaging for the number of available edges.
The strict test only needs the component counts of a smaller graph. -/
namespace OMA.S_half_connected_spanning_subgraphs.Opposite
open SimpleGraph Join
open scoped Classical
variable {n a b t : ℕ} {G H F : SimpleGraph (Fin n)} {x y : Fin n}

noncomputable def cdf (H : SimpleGraph (Fin n)) (j : ℕ) :=
  ways H (fun A => Nat.card A.ConnectedComponent ≤ j)

def tail (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => f b
  | t+1, b => tail f t b + tail f t (b+1)

lemma tail_mono {f g : ℕ → ℕ} (h : ∀ i, f i ≤ g i) (t b : ℕ) :
    tail f t b ≤ tail g t b := by
  induction t generalizing b with
  | zero => exact h _
  | succ t ih => exact Nat.add_le_add (ih b) (ih (b+1))

lemma tail_pair {f : ℕ → ℕ} {Q : ℕ}
    (h : ∀ i j, a ≤ i → b ≤ j → i+j=a+b+t → f i + f j ≤ Q) :
    tail f t a + tail f t b ≤ 2^t * Q := by
  induction t generalizing a b with
  | zero => simpa only [tail,pow_zero,one_mul] using h a b le_rfl le_rfl rfl
  | succ t ih =>
    have h1 := ih (a:=a) (b:=b+1) (fun i j hi hj he => h i j hi (by omega) (by omega))
    have h2 := ih (a:=a+1) (b:=b) (fun i j hi hj he => h i j (by omega) hj (by omega))
    rw [tail,tail,pow_succ,mul_right_comm (2^t)]
    omega

lemma link_eq (hne : x≠y) : (link x y).edgeSet={s(x,y)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [mem_edgeSet,Set.mem_singleton_iff]
    constructor
    · intro e
      have h : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := e.2
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact Sym2.eq_swap
    intro e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact link_edge hne
    exact (link_edge hne).symm

lemma link_count (hne : x≠y) (h : ¬ F.Adj x y) :
    (F ⊔ link x y).edgeSet.ncard = F.edgeSet.ncard + 1 := by
  have he : s(x,y)∉F.edgeSet := fun e => h ((mem_edgeSet _).mp e)
  rw [edgeSet_sup,link_eq hne,Set.union_singleton,Set.ncard_insert_of_notMem he]

def fits (H : SimpleGraph (Fin n)) (b : ℕ) (F : SimpleGraph (Fin n)) :=
  Nat.card (F ⊓ H).ConnectedComponent ≤ (F \ H).edgeSet.ncard+b

lemma one_more (hne : x≠y) (h : ¬H.Adj x y) (hf : ¬F.Adj x y) :
    fits H b (F ⊔ link x y) ↔ fits H (b+1) F := by
  have he : (F ⊔ link x y) ⊓ H = F ⊓ H := by
    rw [inf_sup_right,(avoid h).eq_bot,sup_bot_eq]
  have hd : (F ⊔ link x y) \ H = (F \ H) ⊔ link x y := by
    rw [sup_sdiff,(avoid h).sdiff_eq_left]
  unfold fits
  rw [he,hd,link_count (F:=F \ H) hne (fun hh => hf hh.1),Nat.add_assoc,add_comm 1 b]

lemma ways_fit_step (hle : H ≤ G) (hne : x≠y) (h : ¬G.Adj x y) :
    ways (G ⊔ link x y) (fits H b) = ways G (fits H b) + ways G (fits H (b+1)) := by
  rw [branch hne h,add_comm]
  congr 1
  unfold ways
  apply congrArg Set.ncard
  ext F
  exact and_congr_right fun hf => one_more hne (fun e => h (hle e)) (fun e => h (hf e))

lemma peel (hlt : H < G) :
    ∃ K : SimpleGraph (Fin n), ∃ x y, H ≤ K ∧ x≠y ∧ ¬K.Adj x y ∧ G=K ⊔ link x y := by
  have hex : ∃ i j, G.Adj i j ∧ ¬H.Adj i j := by
    by_contra! h
    exact hlt.not_ge (fun i j e => h i j e)
  obtain ⟨x,y,e,h⟩ := hex
  have hl : link x y ≤ G := by
    intro i j f
    have hm : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := f.2
    rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    exact e.symm
  refine ⟨G \ link x y,x,y,le_sdiff.mpr ⟨hlt.le,(avoid h).symm⟩,e.ne,
    fun f => f.2 (link_edge e.ne),?_⟩
  have := sup_sdiff_inf G (link x y)
  rwa [inf_eq_right.mpr hl,eq_comm] at this

theorem full_tail (hle : H ≤ G) (he : G.edgeSet.ncard=H.edgeSet.ncard+t) (b : ℕ) :
    ways G (fits H b) = tail (cdf H) t b := by
  induction t generalizing b G with
  | zero =>
    have hg : G=H := by
      by_contra h
      have hs := Set.ncard_lt_ncard (edgeSet_strict_mono (lt_of_le_of_ne hle (Ne.symm h)))
        (Set.toFinite _)
      omega
    subst G
    rw [tail,cdf]
    unfold ways
    apply congrArg Set.ncard
    ext F
    apply and_congr_right
    intro hf
    have hd : F \ H = ⊥ := sdiff_eq_bot_iff.mpr hf
    unfold fits
    rw [inf_eq_left.mpr hf,hd,edgeSet_bot,Set.ncard_empty,zero_add]
  | succ t ih =>
    have hlt : H < G := lt_of_le_of_ne hle (by intro h;subst G;omega)
    obtain ⟨K,x,y,hk,hne,h,eq⟩ := peel hlt
    rw [eq,link_count hne h] at he
    have ht : K.edgeSet.ncard=H.edgeSet.ncard+t := by omega
    rw [eq,ways_fit_step hk hne h,tail,ih hk ht,ih hk ht]

theorem binomial_strict (hn : 4≤n) (hg : IsHalfConnected G) (hlt : H<G)
    (he : G.edgeSet.ncard=H.edgeSet.ncard+t) :
    2^G.edgeSet.ncard < 2 * tail (cdf H) t 1 := by
  rw [← full_tail hlt.le he]
  exact rank_strict hn hg hlt

theorem reflected_cdf (hn : 4≤n) (hg : IsHalfConnected G) (hlt : H<G)
    (he : G.edgeSet.ncard=H.edgeSet.ncard+t) :
    ∃ i j, 1 ≤ i ∧ 1 ≤ j ∧ i+j=t+2 ∧ 2^H.edgeSet.ncard < cdf H i + cdf H j := by
  by_contra! h
  have h1 := tail_pair (t:=t) (a:=1) (b:=1) (f:=cdf H) (Q:=2^H.edgeSet.ncard)
    (fun i j hi hj heq => h i j hi hj (by omega))
  have h2 := binomial_strict hn hg hlt he
  rw [he,pow_add,mul_comm] at h2
  omega

#print axioms full_tail
#print axioms binomial_strict
#print axioms reflected_cdf
end OMA.S_half_connected_spanning_subgraphs.Opposite
