import ShrinkOverlap

/-! One of two uniform structural regimes must occur throughout an
unbounded subfamily of half-connected graphs. -/
namespace OMA.S_half_connected_spanning_subgraphs.Pattern
open SimpleGraph Finset Cuts Decompose
open scoped Classical

noncomputable def Nbr {n : ℕ} (G : SimpleGraph (Fin n)) : Fin n → Finset (Fin n) :=
  fun i => G.neighborFinset i

def CommonFamily : Prop :=
  ∃ C : ℕ, 1<C ∧ ∀ p q : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)),
    IsHalfConnected G ∧ Stable G I ∧ p+1 ≤ I.card ∧ q < (common (Nbr G) I).card ∧
      ∃ x ∈ I, G.degree x < C^(p+1)*(common (Nbr G) I).card

def SeparateFamily : Prop :=
  ∀ k d t : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)),
    IsHalfConnected G ∧ Stable G I ∧ I.card=k ∧ (∀ i ∈ I, d < G.degree i) ∧
      Separate (Nbr G) I t

def amount (k t p : ℕ) := (k*t*((p+1)+1)+1)*k

def base (k t : ℕ) := 2^(2*((k*t*2+1)*k+1))

lemma base_gt (k t : ℕ) : 1 < base k t := by
  unfold base
  exact one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega)

lemma amount_bound (k t p : ℕ) :
    amount k t p * 2^amount k t p ≤ (base k t)^(p+1) := by
  let v := amount k t p
  have h1 : v ≤ 2^v := (Nat.lt_two_pow_self (n:=v)).le
  have h2 : v ≤ ((k*t*2+1)*k+1)*(p+1) := by
    unfold v amount
    nlinarith [show 0 ≤ k*t*k*p by omega]
  apply le_trans (Nat.mul_le_mul_right (2^v) h1)
  rw [← pow_add,base,← pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by rw [mul_assoc];omega)

theorem common_of_obstruction (h : {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite)
    (hn : ¬SeparateFamily) : CommonFamily := by
  unfold SeparateFamily at hn
  push Not at hn
  obtain ⟨k,d,t,hd⟩ := hn
  refine ⟨base k t,base_gt _ _,?_⟩
  intro p q
  let M := amount k t p
  let R := M*2^M*q+d
  obtain ⟨n,G,I,_,hI,hg,hi,hg'⟩ := big_stable h M R
  have hv (i) (hmem : i ∈ I) : R < (Nbr G i).card := by
    rw [Nbr,card_neighborFinset_eq_degree]
    exact hg' _ hmem
  have hs : ¬Light (Nbr G) I (p+1) := by
    intro hs
    have hp (i) (hmem : i ∈ I) : 0 < (Nbr G i).card :=
      lt_of_le_of_lt (Nat.zero_le _) (hv _ hmem)
    obtain ⟨J,hJ,hc,he⟩ := sparse_selection hs hp t k (le_of_eq hI.symm)
    exact hd n G J hg (fun i h1 j h2 => hi i (hJ h1) j (hJ h2)) hc
      (fun i h1 => lt_of_le_of_lt (Nat.le_add_left _ _) (hg' i (hJ h1))) he
  unfold Light at hs
  push Not at hs
  obtain ⟨J,hJ,hp,x,hx,he⟩ := hs
  rw [hI] at he
  have hh : q < (common (Nbr G) J).card := by
    by_contra! hq
    have hm := Nat.mul_le_mul_left (M*2^M) hq
    have hl := hv x (hJ hx)
    unfold R at hl
    omega
  refine ⟨n,G,J,hg,fun i h1 j h2 => hi i (hJ h1) j (hJ h2),hp,hh,x,hx,?_⟩
  have hd' : (Nbr G x).card=G.degree x := card_neighborFinset_eq_degree G x
  rw [← hd']
  exact he.trans_le (Nat.mul_le_mul_right _ (amount_bound k t p))

theorem alternatives :
    {n : ℕ | ∃ G : SimpleGraph (Fin n), IsHalfConnected G}.Infinite ↔
      CommonFamily ∨ SeparateFamily := by
  constructor
  · intro h
    exact or_iff_not_imp_right.mpr (common_of_obstruction h)
  rw [unbounded_stable_iff]
  rintro (h|h) r
  · obtain ⟨_,_,hp⟩ := h
    obtain ⟨n,G,I,hg,hi,hc,_⟩ := hp r 0
    exact ⟨n,G,I,hg,hi,hc⟩
  obtain ⟨n,G,I,hg,hi,hc,_⟩ := h (r+1) 1 1
  exact ⟨n,G,I,hg,hi,by omega⟩

def exclusive {n : ℕ} (S : Fin n → Finset (Fin n)) (I : Finset (Fin n)) (i : Fin n) :=
  S i \ Shared S I i

lemma private_bound {n t : ℕ} {I : Finset (Fin n)} {i : Fin n}
    {S : Fin n → Finset (Fin n)} (h : Separate S I t) (hi : i ∈ I) :
    (t-1)*(S i).card ≤ t*(exclusive S I i).card := by
  have he := Nat.mul_le_mul_left t (card_le_card_sdiff_add_card (s:=S i) (t:=Shared S I i))
  rw [Nat.mul_add] at he
  rw [Nat.sub_mul,one_mul]
  unfold exclusive
  have hh := h i hi
  omega

#check alternatives
#print axioms common_of_obstruction
#print axioms alternatives
#print axioms private_bound
end OMA.S_half_connected_spanning_subgraphs.Pattern
