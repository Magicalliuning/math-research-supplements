import Boxes
import Nested

/-! Lower bounds on edge overhead for realizations of the double-copy
conic, and the exact meaning of zero overhead. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Boxes
open SimpleGraph Parity
open scoped Classical
variable {k r h : ℕ} {G : Piece k}

lemma conic_valid (hn : NormHit G) : Valid G (s k) (t k) := by
  unfold NormHit at hn
  constructor
  · change T G < 2 * Y G
    by_contra! he
    have ht : 0 < T G := Nat.two_pow_pos _
    nlinarith only [hn,Nat.mul_self_le_mul_self he,sq_pos_of_pos ht,sq_nonneg (B G)]
  · intro p hp hy hb
    change p ∣ Y G at hy
    change p ∣ B G at hb
    have h1 : p ∣ 17 * Y G ^ 2 := dvd_mul_of_dvd_right (dvd_pow hy (by decide)) _
    have h2 : p ∣ 4 * B G ^ 2 := dvd_mul_of_dvd_right (dvd_pow hb (by decide)) _
    rw [hn] at h1
    have h3 := (Nat.dvd_add_iff_left h2).mpr h1
    apply ((Nat.coprime_two_right.mpr hp).pow_right (4+G.edgeSet.ncard*2)).eq_one_of_dvd
    rw [pow_add,pow_mul]
    exact h3

theorem excess_lower (hn : NormHit G) (hh : HasHeight G h)
    (hr : Blocks G (s k) (t k) r) :
    h + r/2 ≤ G.edgeSet.ncard := by
  obtain ⟨a,b,hp,⟨d,hm,hy,hb⟩⟩ := hh
  have hw : 2^r ∣ Y G * B G := (block_cost (st_ne k) (conic_valid hn) hr).2
  have hv : (2:ℤ)^r ∣ (Y G:ℤ) * B G := by exact_mod_cast hw
  rw [hy,hb,show (2:ℤ)^d*(2*a)*(2^d*b) = a*b*2^(2*d+1) by
    rw [pow_succ,Nat.mul_comm 2 d,pow_mul];ring] at hv
  have ho : (a*b)%2=1 := by rw [Int.mul_emod,hp.oddA,hp.oddB];decide
  have hdiv := remove_odd _ _ _ ho hv
  have hp' : (2:ℤ)^r ≤ 2^(2*d+1) := Int.le_of_dvd (by positivity) hdiv
  have hu := (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).le_iff_le.mp hp'
  omega

private lemma interior_vertex (hk : 0 < k) : ∃ i, i ≠ s k ∧ i ≠ t k := by
  exact ⟨⟨2,by omega⟩,fun he => (by decide : (2:ℕ) ≠ 0) (congrArg Fin.val he),
    fun he => (by decide : (2:ℕ) ≠ 1) (congrArg Fin.val he)⟩

theorem minimal_iff (hk : 0 < k) (hn : NormHit G) (hh : HasHeight G h) :
    G.edgeSet.ncard = h ↔ ∃ c, c (s k) = false ∧ c (t k) = true ∧ Opp G c := by
  have hconn := (one_block (st_ne k) (conic_valid hn) (interior_vertex hk)).2.1
  rw [← split_odd_of_connected (st_ne k) hconn]
  change G.edgeSet.ncard = h ↔ B G % 2 = 1
  obtain ⟨a,b,hp,⟨d,hm,_,hb⟩⟩ := hh
  have ho := hp.oddB
  constructor
  · intro hl
    rw [show d=0 by omega,pow_zero,one_mul] at hb
    omega
  · intro ho'
    by_contra hne
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    rw [hr,pow_succ',mul_assoc] at hb
    omega

theorem no_minimal_split (hn : NormHit G) (hh : HasHeight G G.edgeSet.ncard) :
    ¬ Blocks G (s k) (t k) 2 := by
  intro hb
  have := excess_lower hn hh hb
  omega

#print axioms conic_valid
#print axioms excess_lower
#print axioms minimal_iff
#print axioms no_minimal_split
end OMA.S_half_connected_spanning_subgraphs.Join.Boxes

namespace OMA.S_half_connected_spanning_subgraphs.Join.Boxes
open SimpleGraph Parity
open scoped Classical
variable {k r h : ℕ} {G : Piece k}

theorem tight_count (hk : 0 < k) (hf : Free G)
    (hh : IsHalfConnected (doubleGraph G)) (hp : HasHeight G h)
    (hr : Blocks G (s k) (t k) r) :
    h + r/2 ≤ G.edgeSet.ncard ∧
    (G.edgeSet.ncard = h ↔ ∃ c, c (s k) = false ∧ c (t k) = true ∧ Opp G c) := by
  have hn := (exact_double G hf).mp hh
  exact ⟨excess_lower hn hp hr,minimal_iff hk hn hp⟩


#print axioms tight_count
end OMA.S_half_connected_spanning_subgraphs.Join.Boxes
