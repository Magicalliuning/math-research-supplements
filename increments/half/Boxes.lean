import Parity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The arithmetic budget of independent interiors. Each part of the host
must have wired probability above one half and no common odd divisor in
the wired and split counts. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Boxes
open SimpleGraph Parity
open scoped Classical
variable {n : ℕ} {a b : Fin n} {G : SimpleGraph (Fin n)}

structure Valid (G : SimpleGraph (Fin n)) (a b : Fin n) : Prop where
  high : 2^G.edgeSet.ncard < 2*(wired G a b).ncard
  prim : ∀ d : ℕ, Odd d → d ∣ (wired G a b).ncard → d ∣ (splitSet G a b).ncard → d = 1

def Blocks (G : SimpleGraph (Fin n)) (a b : Fin n) (r : ℕ) : Prop :=
  ∃ f : Fin n → ℕ,
    (∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → G.Adj i j → f i = f j) ∧
    ∀ t < r, ∃ i, i ≠ a ∧ i ≠ b ∧ f i = t

lemma wired_le (G : SimpleGraph (Fin n)) (a b : Fin n) :
    (wired G a b).ncard ≤ 2^G.edgeSet.ncard := by
  rw [← all_count]
  exact Set.ncard_le_ncard (fun _ h => h.1)

lemma wired_strict {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) (G : SimpleGraph (Fin n)) :
    (wired G a b).ncard < 2^G.edgeSet.ncard := by
  rw [← all_count]
  refine Set.ncard_lt_ncard ⟨fun _ h => h.1,?_⟩ (Set.toFinite _)
  intro h
  have hg : (⊥ : SimpleGraph (Fin n)) ∈ wired G a b :=
    h (show (⊥ : SimpleGraph (Fin n)) ≤ G from bot_le)
  rcases hg.2 i with r|r
  · exact ha (reachable_bot.mp r).symm
  · exact hb (reachable_bot.mp r).symm

theorem one_block (hab : a ≠ b) (hv : Valid G a b)
    (hi : ∃ i, i ≠ a ∧ i ≠ b) :
    2 ≤ G.edgeSet.ncard ∧ G.Connected ∧
      2 ∣ (wired G a b).ncard * (splitSet G a b).ncard := by
  obtain ⟨i,ha,hb⟩ := hi
  have hs := wired_strict ha hb G
  have hh := hv.high
  have hm : 2 ≤ G.edgeSet.ncard := by
    by_contra! h
    have h0 : G.edgeSet.ncard = 0 ∨ G.edgeSet.ncard = 1 := by omega
    rcases h0 with h|h <;> rw [h] at hs hh <;> omega
  have byc := split_plus_connected G a b
  have hconn : G.Connected := by
    by_contra hn
    have he : connectingCount G = 0 := by
      unfold connectingCount
      rw [Set.ncard_eq_zero (Set.toFinite _)]
      exact Set.eq_empty_of_forall_notMem (fun _ h => hn (h.2.mono h.1))
    have eq : (splitSet G a b).ncard = (wired G a b).ncard := by omega
    have hy : 0 < (wired G a b).ncard := by omega
    obtain ⟨t,u,hu,hy'⟩ := Nat.exists_eq_two_pow_mul_odd hy.ne'
    have hone := hv.prim u hu (by rw [hy'];exact dvd_mul_left _ _)
      (by rw [eq,hy'];exact dvd_mul_left _ _)
    rw [hone,mul_one] at hy'
    rw [hy'] at hh hs
    have hlt : t < G.edgeSet.ncard := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).lt_iff_lt.mp hs
    rw [← pow_succ'] at hh
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hlt)) hh
  refine ⟨hm,hconn,?_⟩
  by_cases he : (wired G a b).ncard % 2 = 1
  · obtain ⟨_,c,ha,_,hc⟩ := (wired_odd hab G).mp he
    have ho := (connected_odd G a).mpr ⟨hconn,c,ha,hc⟩
    exact dvd_mul_of_dvd_right (show 2 ∣ (splitSet G a b).ncard by omega) _
  exact dvd_mul_of_dvd_left (show 2 ∣ (wired G a b).ncard by omega) _

theorem valid_factor {m k : ℕ} {H : SimpleGraph (Fin m)} {K : SimpleGraph (Fin k)}
    {c d : Fin m} {e f : Fin k}
    (hv : Valid G a b)
    (ht : 2^G.edgeSet.ncard = 2^H.edgeSet.ncard * 2^K.edgeSet.ncard)
    (hy : (wired G a b).ncard = (wired H c d).ncard * (wired K e f).ncard)
    (hb : (splitSet G a b).ncard = (splitSet H c d).ncard * (splitSet K e f).ncard) :
    Valid H c d := by
  constructor
  · have hh := hv.high
    rw [ht,hy] at hh
    by_contra! he
    have hm := Nat.mul_le_mul he (wired_le K e f)
    rw [mul_assoc] at hm
    exact (not_lt_of_ge hm) hh
  · intro p hp h1 h2
    exact hv.prim p hp (by rw [hy];exact dvd_mul_of_dvd_left h1 _)
      (by rw [hb];exact dvd_mul_of_dvd_left h2 _)

#print axioms one_block
#print axioms valid_factor
end OMA.S_half_connected_spanning_subgraphs.Join.Boxes

namespace OMA.S_half_connected_spanning_subgraphs.Join.Boxes
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b : Fin n} {G : SimpleGraph (Fin n)}

private lemma chart (A : Fin n → Prop) (ha : A a) (hb : A b) :
    ∃ m : ℕ, ∃ (f : Fin m ↪ Fin n) (c d : Fin m), f c = a ∧ f d = b ∧
      (∀ i, A (f i)) ∧ (∀ i, A i → ∃ j, f j = i) := by
  let e := (Fintype.equivFin {i // A i}).symm
  let f := e.toEmbedding.trans (Function.Embedding.subtype A)
  have h (i : {i // A i}) : f (e.symm i) = i.val := congrArg Subtype.val (e.apply_symm_apply i)
  exact ⟨_,f,e.symm ⟨a,ha⟩,e.symm ⟨b,hb⟩,h _,h _,fun i => (e i).property,
    fun i hi => ⟨e.symm ⟨i,hi⟩,h _⟩⟩

private lemma frame_counts {m k : ℕ} {H : SimpleGraph (Fin m)} {K : SimpleGraph (Fin k)}
    {c d : Fin m} {e u : Fin k} {f : Fin m ↪ Fin n} {g : Fin k ↪ Fin n}
    (F : Frame f g c d e u) (hne : c ≠ d) (ha : f c = a) (hb : f d = b)
    (he : H.map f ⊔ K.map g = G) (hk : ¬ K.Adj e u) :
    2^G.edgeSet.ncard = 2^H.edgeSet.ncard * 2^K.edgeSet.ncard ∧
    (wired G a b).ncard = (wired H c d).ncard * (wired K e u).ncard ∧
    (splitSet G a b).ncard = (splitSet H c d).ncard * (splitSet K e u).ncard := by
  subst a b G
  have hd := frame_disjoint F H hk
  have hs := split_product F hne (H:=H) hk
  have hc := joined_counts F hd
  have hu := split_plus_connected (H.map f ⊔ K.map g) (f c) (f d)
  exact ⟨joined_total hd,by omega,hs⟩

private lemma is_link {i j : Fin n} (e : (link a b).Adj i j) :
    (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  have hh : (i=a ∧ j=b) ∨ (j=a ∧ i=b) := e.2
  tauto

/-- Separate the last interior label. Both parts keep the two terminals,
but only the left part keeps a possible terminal edge. -/
theorem separate {r : ℕ} (hab : a ≠ b) (h : Blocks G a b (r+1)) :
    ∃ (m k : ℕ) (H : SimpleGraph (Fin m)) (K : SimpleGraph (Fin k))
      (c d : Fin m) (e u : Fin k),
      c ≠ d ∧ e ≠ u ∧ Blocks H c d r ∧ (∃ i, i ≠ e ∧ i ≠ u) ∧
      2^G.edgeSet.ncard = 2^H.edgeSet.ncard * 2^K.edgeSet.ncard ∧
      (wired G a b).ncard = (wired H c d).ncard * (wired K e u).ncard ∧
      (splitSet G a b).ncard = (splitSet H c d).ncard * (splitSet K e u).ncard := by
  obtain ⟨w,hw,showUp⟩ := h
  let L := fun i => i=a ∨ i=b ∨ w i ≠ r
  let R := fun i => i=a ∨ i=b ∨ w i = r
  obtain ⟨m,f,c,d,fc,fd,fl,lf⟩ := chart L (a:=a) (b:=b) (Or.inl rfl) (Or.inr (Or.inl rfl))
  obtain ⟨k,g,e,u,ge,gu,gr,rg⟩ := chart R (a:=a) (b:=b) (Or.inl rfl) (Or.inr (Or.inl rfl))
  have cd : c ≠ d := fun h => hab (fc.symm.trans ((congrArg f h).trans fd))
  have eu : e ≠ u := fun h => hab (ge.symm.trans ((congrArg g h).trans gu))
  have F : Frame f g c d e u := by
    refine ⟨fc.trans ge.symm,fd.trans gu.symm,?_,?_⟩
    · intro i j hij
      have hl := fl i
      have hr := gr j
      rw [← hij] at hr
      have h : f i = a ∨ f i = b := by unfold L at hl;unfold R at hr;tauto
      rcases h with h|h
      · exact Or.inl ⟨f.injective (h.trans fc.symm),g.injective (hij.symm.trans (h.trans ge.symm))⟩
      exact Or.inr ⟨f.injective (h.trans fd.symm),g.injective (hij.symm.trans (h.trans gu.symm))⟩
    · intro i
      by_cases hi : w i = r
      · exact Or.inr (rg i (Or.inr (Or.inr hi)))
      exact Or.inl (lf i (Or.inr (Or.inr hi)))
  let H := G.comap f
  let K := G.comap g ⊓ (link e u)ᶜ
  have hk : ¬ K.Adj e u := fun h => h.2.2 (link_edge eu)
  have he : H.map f ⊔ K.map g = G := by
    apply le_antisymm
    · exact sup_le (map_comap_le f G)
        ((map_monotone g (show K ≤ G.comap g from inf_le_left)).trans (map_comap_le g G))
    intro i j adj
    by_cases h : L i ∧ L j
    · obtain ⟨p,rfl⟩ := lf i h.1
      obtain ⟨q,rfl⟩ := lf j h.2
      exact Or.inl (SimpleGraph.map_adj_apply.mpr adj)
    have hi : R i ∧ R j := by
      have helper (x y) (hxy : G.Adj x y) (hh : ¬(L x ∧ L y)) : R x := by
        by_contra hn
        unfold R at hn
        push Not at hn
        have hy : L y := by
          unfold L
          by_cases hya : y=a
          · exact Or.inl hya
          by_cases hyb : y=b
          · exact Or.inr (Or.inl hyb)
          exact Or.inr (Or.inr ((hw x y hn.1 hn.2.1 hya hyb hxy).symm ▸ hn.2.2))
        exact hh ⟨Or.inr (Or.inr hn.2.2),hy⟩
      exact ⟨helper i j adj h,helper j i adj.symm (fun h' => h h'.symm)⟩
    obtain ⟨p,rfl⟩ := rg i hi.1
    obtain ⟨q,rfl⟩ := rg j hi.2
    refine Or.inr (SimpleGraph.map_adj_apply.mpr ⟨adj,fun heq => adj.ne (congrArg g heq),?_⟩)
    intro ep
    apply h
    rcases is_link ep with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold L <;> simp_all
  refine ⟨m,k,H,K,c,d,e,u,cd,eu,?_,?_,frame_counts F cd fc fd he hk⟩
  · refine ⟨fun i => w (f i),?_,?_⟩
    · intro i j ia ib ja jb hij
      exact hw _ _ (fc ▸ f.injective.ne ia) (fd ▸ f.injective.ne ib)
        (fc ▸ f.injective.ne ja) (fd ▸ f.injective.ne jb) hij
    · intro t ht
      obtain ⟨i,ia,ib,hi⟩ := showUp t (by omega)
      obtain ⟨j,hj⟩ := lf i (Or.inr (Or.inr (by omega)))
      exact ⟨j, fun h => ia (hj.symm.trans ((congrArg f h).trans fc)),
        fun h => ib (hj.symm.trans ((congrArg f h).trans fd)),by simp only [hj,hi]⟩
  · obtain ⟨i,ia,ib,hi⟩ := showUp r (by omega)
    obtain ⟨j,hj⟩ := rg i (Or.inr (Or.inr hi))
    exact ⟨j,fun h => ia (hj.symm.trans ((congrArg g h).trans ge)),
      fun h => ib (hj.symm.trans ((congrArg g h).trans gu))⟩

#print axioms separate
end OMA.S_half_connected_spanning_subgraphs.Join.Boxes

namespace OMA.S_half_connected_spanning_subgraphs.Join.Boxes
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b : Fin n} {G : SimpleGraph (Fin n)}

theorem block_cost {r : ℕ} (hab : a ≠ b) (hv : Valid G a b) (h : Blocks G a b r) :
    2*r ≤ G.edgeSet.ncard ∧ 2^r ∣ (wired G a b).ncard * (splitSet G a b).ncard := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    obtain ⟨m,k,H,K,c,d,e,u,hcd,heu,hL,hR,ht,hy,hb⟩ := separate hab h
    have vl := valid_factor hv ht hy hb
    have vr := valid_factor hv (ht.trans (mul_comm _ _)) (hy.trans (mul_comm _ _))
      (hb.trans (mul_comm _ _))
    obtain ⟨hm,hf⟩ := ih hcd vl hL
    obtain ⟨hk,_,hs⟩ := one_block heu vr hR
    rw [← pow_add] at ht
    have he := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective ht
    refine ⟨by omega,?_⟩
    rw [pow_succ,hy,hb,mul_mul_mul_comm (wired H c d).ncard]
    exact mul_dvd_mul hf hs

/-- For any half graph, if the interior has at least r components then
2^r divides the square of the split count. -/
theorem half_square {r : ℕ} (hab : a ≠ b) (hh : IsHalfConnected G) (h : Blocks G a b r) :
    2^r ∣ (splitSet G a b).ncard ^ 2 := by
  by_cases hr : r=0
  · rw [hr,pow_zero];exact one_dvd _
  by_cases hz : (splitSet G a b).ncard = 0
  · rw [hz];simp
  have hs := split_plus_connected G a b
  unfold IsHalfConnected at hh
  have hv : Valid G a b := by
    refine ⟨by omega,?_⟩
    intro p hp h1 h2
    apply ((Nat.coprime_two_right.mpr hp).pow_right G.edgeSet.ncard).eq_one_of_dvd
    rw [← hh]
    exact dvd_mul_of_dvd_right (by rw [← hs] at h1;exact (Nat.dvd_add_iff_right h2).mpr h1) _
  obtain ⟨hm,hd⟩ := block_cost hab hv h
  have hc : 2^r ∣ connectingCount G := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [← pow_succ',hh]
    exact pow_dvd_pow _ (by omega)
  rw [← hs,add_mul] at hd
  rw [sq]
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hc _)).mpr hd

theorem half_split {r : ℕ} (hab : a ≠ b) (hh : IsHalfConnected G) (h : Blocks G a b r) :
    2^((r+1)/2) ∣ (splitSet G a b).ncard := by
  by_cases hz : (splitSet G a b).ncard = 0
  · rw [hz];exact dvd_zero _
  have he := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
    (pow_ne_zero 2 hz)).mp (half_square hab hh h)
  rw [sq, Nat.factorization_mul hz hz, Finsupp.add_apply] at he
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hz).mpr (by omega)

#print axioms block_cost
#print axioms half_square
#print axioms half_split
end OMA.S_half_connected_spanning_subgraphs.Join.Boxes
