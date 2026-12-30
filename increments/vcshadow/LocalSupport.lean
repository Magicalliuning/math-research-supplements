import LocalBridge

/-!
# A common ordinary endpoint suffices

If two near-complete exchanges share one endpoint then, unless the
other endpoint already lies in the first support, fewer than k points
of the first exchange support are absent from the second. Hence the
local supports in a LocalFrame agree.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k : ℕ} {x y z : α} {Z : Finset α}

theorem overlap_exchanges (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hk : 2 ≤ k)
    (hd : NearComplete k (twins x y F)) (hg : NearComplete k (twins x z F))
    (hz : z ∉ usedPoints (twins x y F)) :
    (usedPoints (twins x y F) \ usedPoints (twins x z F)).card < k := by
  by_contra! hn
  obtain ⟨s,hs,hw,_,_⟩ := hd.fills (by omega)
  obtain ⟨U,hu,hc⟩ := hg.miss_many hk (by omega) hn
  obtain ⟨hxu,_,ha,hb,hxz⟩ := (twins_iff hac).mp hu
  have hd' : NearComplete k (twins y x F) := by rw [exchange_symm hac y x];exact hd
  have hh := near_swap_cover hac hv hk hd' ha hb (mem_insert_self _ _) (by simp [hxz,hxu])
  rw [exchange_symm hac y x] at hh
  apply hh.not_ge
  refine hc.trans (card_le_card ?_)
  intro i hi
  obtain ⟨hiw,hin⟩ := mem_sdiff.mp hi
  have hix : i ≠ x := by
    obtain ⟨T,ht,ht'⟩ := mem_used.mp hiw
    exact fun he => (twins_lift hac ht).1 (he ▸ ht')
  have hiz : i ≠ z := fun e => hz (e ▸ hiw)
  exact mem_sdiff.mpr ⟨hiw,by simp [hix,hiz,hin]⟩

variable [Fintype α]

theorem LocalFrame.star (h : LocalFrame k F Z) (p : Available k F Z x y)
    (q : Available k F Z x z) : pairSupport F x y = pairSupport F x z := by
  by_cases hz : z ∈ usedPoints (twins x y F)
  · exact (h.turn p q.right (h.back p hz) q.ne.symm).2.symm
  have hlt := overlap_exchanges h.ac h.vc h.two (h.near p) (h.near q) hz
  obtain ⟨w,hw⟩ := sdiff_nonempty.mpr (show ¬ usedPoints (twins x y F) \ Z ⊆
      usedPoints (twins x y F) \ usedPoints (twins x z F) from
    fun he => hlt.not_ge ((h.ordinary p).trans (card_le_card he)))
  obtain ⟨hw',hn⟩ := mem_sdiff.mp hw
  obtain ⟨hwp,hwz⟩ := mem_sdiff.mp hw'
  have hwq : w ∈ usedPoints (twins x z F) := by
    by_contra hno
    exact hn (mem_sdiff.mpr ⟨hwp,hno⟩)
  have hwx : w ≠ x := fun he => (h.ends_out x y).1 (he ▸ hwp)
  exact (h.turn p hwz (h.back p hwp) hwx).2.symm.trans
    (h.turn q hwz (h.back q hwq) hwx).2

theorem LocalFrame.through (h : LocalFrame k F Z) (p : Available k F Z x y)
    {B : Finset α} (hb : B ∈ F) (hxb : x ∈ B) : B ⊆ pairSupport F x y := by
  have hk := h.two
  have ho := h.sep.outside B hb
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ B \ Z ⊆ {x} from fun he => by
    have := card_le_card he
    rw [card_singleton] at this
    omega)
  obtain ⟨hz',hnx⟩ := mem_sdiff.mp hz
  obtain ⟨hzb,hzZ⟩ := mem_sdiff.mp hz'
  have hzx : z ≠ x := fun e => hnx (mem_singleton.mpr e)
  have q := h.available p.left hzZ (mem_nbr.mpr ⟨hzx,B,hb,hxb,hzb⟩)
  rw [h.star p q]
  exact fun _ hi => in_pair.mpr ⟨B,hb,hxb,hzb,hi⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.overlap_exchanges
#print axioms VCShadow.FieldProof.LocalFrame.star
#print axioms VCShadow.FieldProof.LocalFrame.through
