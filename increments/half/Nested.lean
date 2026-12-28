import ProductGap
import Double

/-! A lower bound on the edges needed for a repeated hit of the conic
with arbitrarily changing additions along the same terminal pair. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join
open SimpleGraph
variable {k l : ℕ}

theorem wired_lt {H : Piece k} (hk : 0 < k) : Y H < T H := by
  unfold Y T
  rw [← all_count]
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine ⟨fun _ h => h.1,?_⟩
  intro h
  have hg : (⊥ : Piece k) ∈ wired H (s k) (t k) := h (show (⊥ : Piece k) ≤ H from bot_le)
  rcases hg.2 ⟨2,by omega⟩ with h|h
  · exact (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val (reachable_bot.mp h))
  · exact (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val (reachable_bot.mp h))

private theorem split_pos {H : Piece k} (he : NormHit H) : 0 < B H := by
  by_contra! h
  unfold NormHit at he
  rw [show B H = 0 by omega] at he
  have ht : (T H)^2%3 = 1 := by
    unfold T
    induction H.edgeSet.ncard with
    | zero => decide
    | succ n ih => rw [pow_succ 2 n,mul_pow,Nat.mul_mod,ih];decide
  have hx : 17*(Y H)^2%3 = (16*(T H)^2+4*0^2)%3 := congrArg (fun n : ℕ => n%3) he
  rw [Nat.add_mod,Nat.mul_mod 16,ht,Nat.mul_mod 17,Nat.pow_mod (Y H)] at hx
  rcases (show Y H%3=0 ∨ Y H%3=1 ∨ Y H%3=2 by omega) with ha|ha|ha <;>
    rw [ha] at hx <;> contradiction

def HasHeight (H : Piece k) (h : ℕ) : Prop :=
  ∃ a b : ℤ, Profile H.edgeSet.ncard (Y H) (B H) h a b

theorem has_height {H : Piece k} (hk : 0 < k) (he : NormHit H) :
    ∃ h : ℕ, HasHeight H h := by
  have hb := split_pos he
  have hy := part_sum H
  have hc := wired_lt (H:=H) hk
  unfold NormHit T at he
  unfold T at hc
  exact normalize (m:=H.edgeSet.ncard) (Y:=Y H) (B:=B H)
    (by exact_mod_cast (show 0 < Y H by omega)) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast he)

private theorem odd_unique {x y : ℤ} {p q : ℕ}
    (hx : x%2=1) (hy : y%2=1) (he : 2^p*x=2^q*y) : p=q := by
  have aux (i j : ℕ) (a b : ℤ) (ha : a%2=1) (hh : 2^i*a=2^j*b) : j ≤ i := by
    by_contra! h
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
    rw [hr, pow_add, pow_succ (2:ℤ) i, mul_assoc, mul_assoc] at hh
    have hq := mul_left_cancel₀ (show (2:ℤ)^i ≠ 0 by positivity) hh
    omega
  exact le_antisymm (aux _ _ _ _ hy he.symm) (aux _ _ _ _ hx he)

theorem height_unique {H : Piece k} {h j : ℕ} (hh : HasHeight H h)
    (hj : HasHeight H j) : h = j := by
  obtain ⟨a,b,hp,⟨d,hm,_,hb⟩⟩ := hh
  obtain ⟨c,e,hq,⟨f,hn,_,he⟩⟩ := hj
  have := odd_unique hp.oddB hq.oddB (hb.symm.trans he)
  omega

theorem free_glue {H : Piece k} {K : Piece l} (h : Free H) (f : Free K) :
    Free (glueTwo H K) := by
  change ¬(H.map (leftMap k l) ⊔ K.map (rightMap k l)).Adj
    (leftMap k l (s k)) (leftMap k l (t k))
  rw [sup_adj,SimpleGraph.map_adj_apply, (setup k l).source,
    (setup k l).target,SimpleGraph.map_adj_apply]
  exact not_or.mpr ⟨h,f⟩

theorem nested_growth (H : Piece k) (K : Piece l)
    (hk : 0 < k) (hl : 0 < l) (hf : Free H) (kf : Free K)
    (h1 : IsHalfConnected (doubleGraph H))
    (h2 : IsHalfConnected (doubleGraph (glueTwo H K))) :
    ∃ h j : ℕ, HasHeight H h ∧ HasHeight (glueTwo H K) (h+j) ∧
      4*h ≤ j+1 ∧ j ≤ K.edgeSet.ncard := by
  have hh := (exact_double H hf).mp h1
  have hg := (exact_double _ (free_glue hf kf)).mp h2
  obtain ⟨h,a,b,hp⟩ := has_height hk hh
  obtain ⟨ht,hy,hb⟩ := glue_counts H K kf
  have hz := split_pos hg
  rw [hb] at hz
  have hz' := Nat.pos_of_mul_pos_left hz
  have hu := part_sum K
  have hc := wired_lt (H:=K) hl
  unfold T at hc ht
  unfold NormHit T at hg
  rw [ht,hy,hb,← pow_add] at hg
  have hm : (glueTwo H K).edgeSet.ncard = H.edgeSet.ncard + K.edgeSet.ncard := by
    rw [← pow_add] at ht
    exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective ht
  obtain ⟨j,y,z,hj,hn,ht'⟩ := profile_growth (n:=K.edgeSet.ncard) (R:=Y K) (S:=B K) hp
    (by exact_mod_cast hz') (by exact_mod_cast (show B K ≤ Y K by omega))
    (by exact_mod_cast hc) (by exact_mod_cast hg)
  refine ⟨h,j,⟨a,b,hp⟩,⟨a*y,b*z,?_⟩,hj,hn⟩
  rw [hm,hy,hb]
  push_cast
  exact ht'

#print axioms has_height
#print axioms height_unique
#print axioms nested_growth
end OMA.S_half_connected_spanning_subgraphs.Join
