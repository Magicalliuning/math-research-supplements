import PrefixesSixK3Corners0

/-! Check all stored projection corner evaluations on this page together. -/
noncomputable section
namespace Qutrit.VertexPage30
open Qutrit.BernsteinCore Qutrit.PrefixesSixK3
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

structure Vertex where
  pos : Nat × Nat
  r : List S
  s0 : CornerEval
  s1 : CornerEval
  s2 : CornerEval
  s3 : CornerEval
  s4 : CornerEval

def page : List Vertex :=
  [⟨(16,16),r_16_16,c_16_16_s0,c_16_16_s1,c_16_16_s2,c_16_16_s3,c_16_16_s4⟩,
   ⟨(16,24),r_16_24,c_16_24_s0,c_16_24_s1,c_16_24_s2,c_16_24_s3,c_16_24_s4⟩,
   ⟨(24,8),r_24_8,c_24_8_s0,c_24_8_s1,c_24_8_s2,c_24_8_s3,c_24_8_s4⟩,
   ⟨(24,16),r_24_16,c_24_16_s0,c_24_16_s1,c_24_16_s2,c_24_16_s3,c_24_16_s4⟩,
   ⟨(24,24),r_24_24,c_24_24_s0,c_24_24_s1,c_24_24_s2,c_24_24_s3,c_24_24_s4⟩,
   ⟨(24,32),r_24_32,c_24_32_s0,c_24_32_s1,c_24_32_s2,c_24_32_s3,c_24_32_s4⟩,
   ⟨(28,0),r_28_0,c_28_0_s0,c_28_0_s1,c_28_0_s2,c_28_0_s3,c_28_0_s4⟩,
   ⟨(28,4),r_28_4,c_28_4_s0,c_28_4_s1,c_28_4_s2,c_28_4_s3,c_28_4_s4⟩,
   ⟨(28,8),r_28_8,c_28_8_s0,c_28_8_s1,c_28_8_s2,c_28_8_s3,c_28_8_s4⟩,
   ⟨(32,0),r_32_0,c_32_0_s0,c_32_0_s1,c_32_0_s2,c_32_0_s3,c_32_0_s4⟩,
   ⟨(32,4),r_32_4,c_32_4_s0,c_32_4_s1,c_32_4_s2,c_32_4_s3,c_32_4_s4⟩,
   ⟨(32,8),r_32_8,c_32_8_s0,c_32_8_s1,c_32_8_s2,c_32_8_s3,c_32_8_s4⟩,
   ⟨(32,16),r_32_16,c_32_16_s0,c_32_16_s1,c_32_16_s2,c_32_16_s3,c_32_16_s4⟩,
   ⟨(32,24),r_32_24,c_32_24_s0,c_32_24_s1,c_32_24_s2,c_32_24_s3,c_32_24_s4⟩,
   ⟨(32,32),r_32_32,c_32_32_s0,c_32_32_s1,c_32_32_s2,c_32_32_s3,c_32_32_s4⟩,
   ⟨(32,48),r_32_48,c_32_48_s0,c_32_48_s1,c_32_48_s2,c_32_48_s3,c_32_48_s4⟩,
   ⟨(40,0),r_40_0,c_40_0_s0,c_40_0_s1,c_40_0_s2,c_40_0_s3,c_40_0_s4⟩]

def Valid (v : Vertex) : Prop :=
  isValidCornerSix 3902 v.r = true ∧
  evalCorner v.r entries_s0 = v.s0 ∧
  evalCorner v.r entries_s1 = v.s1 ∧
  evalCorner v.r entries_s2 = v.s2 ∧
  evalCorner v.r entries_s3 = v.s3 ∧
  evalCorner v.r entries_s4 = v.s4

theorem site_count : page.length = 17 := rfl
theorem sites_distinct : (page.map Vertex.pos).Nodup := by decide

theorem all_vertices : ∀ v ∈ page, Valid v := by
  intro v hv
  simp only [page,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hr_16_16,hc_16_16_s0,hc_16_16_s1,hc_16_16_s2,hc_16_16_s3,hc_16_16_s4⟩
  · exact ⟨hr_16_24,hc_16_24_s0,hc_16_24_s1,hc_16_24_s2,hc_16_24_s3,hc_16_24_s4⟩
  · exact ⟨hr_24_8,hc_24_8_s0,hc_24_8_s1,hc_24_8_s2,hc_24_8_s3,hc_24_8_s4⟩
  · exact ⟨hr_24_16,hc_24_16_s0,hc_24_16_s1,hc_24_16_s2,hc_24_16_s3,hc_24_16_s4⟩
  · exact ⟨hr_24_24,hc_24_24_s0,hc_24_24_s1,hc_24_24_s2,hc_24_24_s3,hc_24_24_s4⟩
  · exact ⟨hr_24_32,hc_24_32_s0,hc_24_32_s1,hc_24_32_s2,hc_24_32_s3,hc_24_32_s4⟩
  · exact ⟨hr_28_0,hc_28_0_s0,hc_28_0_s1,hc_28_0_s2,hc_28_0_s3,hc_28_0_s4⟩
  · exact ⟨hr_28_4,hc_28_4_s0,hc_28_4_s1,hc_28_4_s2,hc_28_4_s3,hc_28_4_s4⟩
  · exact ⟨hr_28_8,hc_28_8_s0,hc_28_8_s1,hc_28_8_s2,hc_28_8_s3,hc_28_8_s4⟩
  · exact ⟨hr_32_0,hc_32_0_s0,hc_32_0_s1,hc_32_0_s2,hc_32_0_s3,hc_32_0_s4⟩
  · exact ⟨hr_32_4,hc_32_4_s0,hc_32_4_s1,hc_32_4_s2,hc_32_4_s3,hc_32_4_s4⟩
  · exact ⟨hr_32_8,hc_32_8_s0,hc_32_8_s1,hc_32_8_s2,hc_32_8_s3,hc_32_8_s4⟩
  · exact ⟨hr_32_16,hc_32_16_s0,hc_32_16_s1,hc_32_16_s2,hc_32_16_s3,hc_32_16_s4⟩
  · exact ⟨hr_32_24,hc_32_24_s0,hc_32_24_s1,hc_32_24_s2,hc_32_24_s3,hc_32_24_s4⟩
  · exact ⟨hr_32_32,hc_32_32_s0,hc_32_32_s1,hc_32_32_s2,hc_32_32_s3,hc_32_32_s4⟩
  · exact ⟨hr_32_48,hc_32_48_s0,hc_32_48_s1,hc_32_48_s2,hc_32_48_s3,hc_32_48_s4⟩
  · exact ⟨hr_40_0,hc_40_0_s0,hc_40_0_s1,hc_40_0_s2,hc_40_0_s3,hc_40_0_s4⟩

#print axioms site_count
#print axioms sites_distinct
#print axioms all_vertices
end Qutrit.VertexPage30
