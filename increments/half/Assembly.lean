import Core
import Mathlib.Tactic.Linarith

/-! Two disjoint interiors and exactly two shared vertices. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join
open SimpleGraph

abbrev Piece (k : ℕ) := SimpleGraph (Fin (k+2))
def s (k : ℕ) : Fin (k+2) := ⟨0,by omega⟩
def t (k : ℕ) : Fin (k+2) := ⟨1,by omega⟩
theorem st_ne (k : ℕ) : s k ≠ t k := fun he => Nat.zero_ne_one (congrArg Fin.val he)

def leftMap (k l : ℕ) : Fin (k+2) ↪ Fin (k+l+2) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (@Fin.val (k+l+2)) h)⟩

def rightMap (k l : ℕ) : Fin (l+2) ↪ Fin (k+l+2) where
  toFun i := ⟨if i.val < 2 then i.val else k+i.val, by split <;> omega⟩
  inj' := by
    intro i j he
    have h : (if i.val < 2 then i.val else k+i.val) =
        (if j.val < 2 then j.val else k+j.val) := congrArg Fin.val he
    apply Fin.ext
    split_ifs at h <;> omega

theorem setup (k l : ℕ) : Frame (leftMap k l) (rightMap k l) (s k) (t k) (s l) (t l) where
  source := rfl
  target := rfl
  meet := by
    intro i j he
    have h : i.val = (if j.val < 2 then j.val else k+j.val) := congrArg Fin.val he
    split at h
    · by_cases hi : i.val = 0
      · left; exact ⟨Fin.ext hi, Fin.ext (h.symm.trans hi)⟩
      · right; exact ⟨Fin.ext (show i.val = 1 by omega), Fin.ext (show j.val = 1 by omega)⟩
    · omega
  cover := by
    intro z
    by_cases h : z.val < k+2
    · exact Or.inl ⟨⟨z.val,h⟩,rfl⟩
    · refine Or.inr ⟨⟨z.val-k,by omega⟩, Fin.ext ?_⟩
      change (if z.val-k < 2 then z.val-k else k+(z.val-k)) = z.val
      split <;> omega

variable {k l : ℕ}
def glueTwo (H : Piece k) (K : Piece l) : Piece (k+l) :=
  H.map (leftMap k l) ⊔ K.map (rightMap k l)

noncomputable def Y (H : Piece k) := (wired H (s k) (t k)).ncard
noncomputable def B (H : Piece k) := (splitSet H (s k) (t k)).ncard
noncomputable def T (H : Piece k) := 2 ^ H.edgeSet.ncard
def Free (H : Piece k) := ¬H.Adj (s k) (t k)

theorem part_sum (H : Piece k) : B H + connectingCount H = Y H :=
  split_plus_connected H (s k) (t k)

theorem glue_counts (H : Piece k) (K : Piece l) (hk : Free K) :
    T (glueTwo H K) = T H * T K ∧
    Y (glueTwo H K) = Y H * Y K ∧ B (glueTwo H K) = B H * B K := by
  have hd := frame_disjoint (setup k l) H hk
  have hb : B (glueTwo H K) = B H * B K := split_product (setup k l) (st_ne k) hk
  have hc : connectingCount (glueTwo H K) + B H * B K = Y H * Y K :=
    joined_counts (setup k l) hd
  have hu := part_sum (glueTwo H K)
  exact ⟨joined_total hd, by omega, hb⟩

theorem glue_iff (H : Piece k) (K : Piece l) (hk : Free K) :
    IsHalfConnected (glueTwo H K) ↔ 2 * (Y H * Y K) = T H * T K + 2 * (B H * B K) := by
  obtain ⟨ht,hy,hb⟩ := glue_counts H K hk
  have hc := part_sum (glueTwo H K)
  change 2 * connectingCount (glueTwo H K) = T (glueTwo H K) ↔ _
  omega

#print axioms setup
#print axioms glue_counts
#print axioms glue_iff
end OMA.S_half_connected_spanning_subgraphs.Join
