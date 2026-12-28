import JoinCounting
import TableCertificate

/-! Recover both terminal counts from two ordinary connected counts,
by adding the terminal edge once. -/
open SimpleGraph
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.Join

variable {k l n : ℕ} {a b : Fin k} {c d : Fin l}
variable {H A : SimpleGraph (Fin k)} {K : SimpleGraph (Fin l)}
variable {f : Fin k ↪ Fin n} {g : Fin l ↪ Fin n}

def link (a b : Fin k) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel fun x y => x = a ∧ y = b

lemma link_edge (h : a ≠ b) : (link a b).Adj a b :=
  ⟨h,Or.inl ⟨rfl,rfl⟩⟩

private lemma avoid (h : ¬H.Adj a b) : Disjoint (link a b) H := by
  rw [disjoint_iff_inf_le]
  intro i j he
  have hm : (i = a ∧ j = b) ∨ (j = a ∧ i = b) := he.1.2
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (h he.2).elim
  · exact (h he.2.symm).elim

private lemma forget (h : A ≤ H ⊔ link a b) (hn : ¬A.Adj a b) : A ≤ H := by
  have hd := avoid hn
  calc
    A = (H ⊔ link a b) ⊓ A := (inf_eq_right.mpr h).symm
    _ ≤ H := by rw [inf_sup_right,hd.eq_bot,sup_bot_eq]; exact inf_le_left

lemma with_link (A : SimpleGraph (Fin k)) (h : a ≠ b) :
    (A ⊔ link a b).Connected ↔ touches A a b := by
  constructor
  · intro hc
    let P := fun i => A.Reachable a i ∨ A.Reachable b i
    have pa : P a := Or.inl (Reachable.refl _)
    have pb : P b := Or.inr (Reachable.refl _)
    have hs (i j) (he : (A ⊔ link a b).Adj i j) : P i ↔ P j := by
      rcases (sup_adj _ _ _ _).mp he with he|he
      · exact or_congr (reach_iff a he) (reach_iff b he)
      · have hm : (i = a ∧ j = b) ∨ (j = a ∧ i = b) := he.2
        rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact iff_of_true pa pb
        · exact iff_of_true pb pa
    exact fun i => (propagate hc P hs a i).mp pa
  · intro ht
    rw [connected_iff_exists_forall_reachable]
    refine ⟨a, fun i => ?_⟩
    rcases ht i with h'|h'
    · exact h'.mono le_sup_left
    · exact ((link_edge h).reachable.mono le_sup_right).trans (h'.mono le_sup_left)

theorem more_links (h : a ≠ b) (hn : ¬H.Adj a b) :
    connectingCount (H ⊔ link a b) = (wired H a b).ncard + connectingCount H := by
  let C := {G : SimpleGraph (Fin k) | G ≤ H ∧ G.Connected}
  let D := {G : SimpleGraph (Fin k) | G ≤ H ⊔ link a b ∧ G.Connected}
  have hsub : C ⊆ D := fun _ hg => ⟨hg.1.trans le_sup_left,hg.2⟩
  have he : (wired H a b).ncard = (D \ C).ncard := by
    refine Set.ncard_congr (fun A _ => A ⊔ link a b) ?_ ?_ ?_
    · rintro G ⟨hG,ht⟩
      refine ⟨⟨sup_le_sup hG le_rfl, (with_link G h).mpr ht⟩, ?_⟩
      intro hh
      exact hn (hh.1 (Or.inr (link_edge h)))
    · intro A B hA hB he
      have ht := congrArg (fun G => G ⊓ H) he
      rwa [inf_sup_right, inf_sup_right, (avoid hn).eq_bot, sup_bot_eq, sup_bot_eq,
        inf_eq_left.mpr hA.1, inf_eq_left.mpr hB.1] at ht
    · rintro G ⟨⟨hG,hc⟩,hno⟩
      have hab : G.Adj a b := by
        by_contra he
        exact hno ⟨forget hG he,hc⟩
      have hl : link a b ≤ G := by
        intro i j e
        have hm : (i = a ∧ j = b) ∨ (j = a ∧ i = b) := e.2
        rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hab
        · exact hab.symm
      have he : (G ⊓ H) ⊔ link a b = G := by
        calc
          _ = (G ⊓ H) ⊔ (G ⊓ link a b) := by rw [inf_eq_right.mpr hl]
          _ = G := by rw [← inf_sup_left,inf_eq_left.mpr hG]
      refine ⟨G ⊓ H,⟨inf_le_right,(with_link _ h).mp ?_⟩,he⟩
      rwa [he]
  rw [he]
  exact (Set.ncard_sdiff_add_ncard_of_subset hsub).symm

theorem split_links (H : SimpleGraph (Fin k)) (a b : Fin k) :
    splitSet (H ⊔ link a b) a b = splitSet H a b := by
  ext A
  constructor
  · rintro ⟨⟨hA,hw⟩,hr⟩
    exact ⟨⟨forget hA (fun he => hr he.reachable),hw⟩,hr⟩
  · rintro ⟨⟨hA,hw⟩,hr⟩
    exact ⟨⟨hA.trans le_sup_left,hw⟩,hr⟩

lemma list_link (L : List (Fin k × Fin k)) (a b : Fin k) :
    RootDP.listed ((a,b)::L).toFinset = RootDP.listed L.toFinset ⊔ link a b := by
  ext i j
  simp only [RootDP.listed, link, fromRel_adj, sup_adj, List.mem_toFinset, List.mem_cons,
    Prod.mk.injEq]
  tauto

structure Stats (H : SimpleGraph (Fin k)) (a b : Fin k) (m Y B : ℕ) : Prop where
  edges : 2 ^ H.edgeSet.ncard = 2 ^ m
  wired_eq : (wired H a b).ncard = Y
  split_eq : (splitSet H a b).ncard = B

theorem make_stats {m C Y B : ℕ} (h : a ≠ b) (hn : ¬H.Adj a b)
    (h₀ : connectingCount H = C ∧ 2 ^ H.edgeSet.ncard = 2 ^ m)
    (h₁ : connectingCount (H ⊔ link a b) = Y+C ∧
      2 ^ (H ⊔ link a b).edgeSet.ncard = 2 ^ (m+1))
    (hb : B+C = Y) : Stats H a b m Y B ∧ Stats (H ⊔ link a b) a b (m+1) (2*Y) B := by
  have hC := h₀.1
  have hD := h₁.1
  have he := more_links h hn
  have hs := split_plus_connected H a b
  have hs' := split_plus_connected (H ⊔ link a b) a b
  rw [split_links] at hs'
  refine ⟨⟨h₀.2,by omega,by omega⟩, ⟨h₁.2,by omega,?_⟩⟩
  rw [split_links]
  omega

theorem join_stats {m₁ m₂ y₁ y₂ b₁ b₂ C M : ℕ}
    (F : Frame f g a b c d) (h : ¬K.Adj c d)
    (h₁ : Stats H a b m₁ y₁ b₁) (h₂ : Stats K c d m₂ y₂ b₂)
    (hm : m₁+m₂ = M) (hc : C + b₁*b₂ = y₁*y₂) (ht : 2*C = 2^M) :
    IsHalfConnected (H.map f ⊔ K.map g) ∧
      (H.map f ⊔ K.map g).edgeSet.ncard = M ∧
      connectingCount (H.map f ⊔ K.map g) = C := by
  have hd := frame_disjoint F H h
  have hp := joined_total hd
  have hq := joined_counts F hd
  rw [h₁.edges,h₂.edges,← pow_add,hm] at hp
  rw [h₁.split_eq,h₂.split_eq,h₁.wired_eq,h₂.wired_eq,← hc] at hq
  have he := Nat.add_right_cancel hq
  have hM : (H.map f ⊔ K.map g).edgeSet.ncard = M := by
    rcases lt_trichotomy (H.map f ⊔ K.map g).edgeSet.ncard M with hlt|heq|hgt
    · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) hlt).ne hp).elim
    · exact heq
    · exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) hgt).ne hp.symm).elim
  exact ⟨by unfold IsHalfConnected; rw [he,hp,ht],hM,he⟩

#print axioms more_links
#print axioms make_stats
#print axioms join_stats

end OMA.S_half_connected_spanning_subgraphs.Join
