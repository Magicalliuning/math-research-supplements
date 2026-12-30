import PrefixesSixK3Corners1

/-! Check all stored projection corner evaluations on this page together. -/
noncomputable section
namespace Qutrit.VertexPage31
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
  [⟨(40,8),r_40_8,c_40_8_s0,c_40_8_s1,c_40_8_s2,c_40_8_s3,c_40_8_s4⟩,
   ⟨(40,16),r_40_16,c_40_16_s0,c_40_16_s1,c_40_16_s2,c_40_16_s3,c_40_16_s4⟩,
   ⟨(40,24),r_40_24,c_40_24_s0,c_40_24_s1,c_40_24_s2,c_40_24_s3,c_40_24_s4⟩,
   ⟨(40,32),r_40_32,c_40_32_s0,c_40_32_s1,c_40_32_s2,c_40_32_s3,c_40_32_s4⟩,
   ⟨(48,0),r_48_0,c_48_0_s0,c_48_0_s1,c_48_0_s2,c_48_0_s3,c_48_0_s4⟩,
   ⟨(48,8),r_48_8,c_48_8_s0,c_48_8_s1,c_48_8_s2,c_48_8_s3,c_48_8_s4⟩,
   ⟨(48,16),r_48_16,c_48_16_s0,c_48_16_s1,c_48_16_s2,c_48_16_s3,c_48_16_s4⟩,
   ⟨(48,24),r_48_24,c_48_24_s0,c_48_24_s1,c_48_24_s2,c_48_24_s3,c_48_24_s4⟩,
   ⟨(48,32),r_48_32,c_48_32_s0,c_48_32_s1,c_48_32_s2,c_48_32_s3,c_48_32_s4⟩,
   ⟨(48,48),r_48_48,c_48_48_s0,c_48_48_s1,c_48_48_s2,c_48_48_s3,c_48_48_s4⟩,
   ⟨(48,64),r_48_64,c_48_64_s0,c_48_64_s1,c_48_64_s2,c_48_64_s3,c_48_64_s4⟩,
   ⟨(64,0),r_64_0,c_64_0_s0,c_64_0_s1,c_64_0_s2,c_64_0_s3,c_64_0_s4⟩,
   ⟨(64,16),r_64_16,c_64_16_s0,c_64_16_s1,c_64_16_s2,c_64_16_s3,c_64_16_s4⟩,
   ⟨(64,32),r_64_32,c_64_32_s0,c_64_32_s1,c_64_32_s2,c_64_32_s3,c_64_32_s4⟩,
   ⟨(64,48),r_64_48,c_64_48_s0,c_64_48_s1,c_64_48_s2,c_64_48_s3,c_64_48_s4⟩,
   ⟨(64,64),r_64_64,c_64_64_s0,c_64_64_s1,c_64_64_s2,c_64_64_s3,c_64_64_s4⟩]

def Valid (v : Vertex) : Prop :=
  isValidCornerSix 3902 v.r = true ∧
  evalCorner v.r entries_s0 = v.s0 ∧
  evalCorner v.r entries_s1 = v.s1 ∧
  evalCorner v.r entries_s2 = v.s2 ∧
  evalCorner v.r entries_s3 = v.s3 ∧
  evalCorner v.r entries_s4 = v.s4

theorem site_count : page.length = 16 := rfl
theorem sites_distinct : (page.map Vertex.pos).Nodup := by decide

theorem all_vertices : ∀ v ∈ page, Valid v := by
  intro v hv
  simp only [page,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hr_40_8,hc_40_8_s0,hc_40_8_s1,hc_40_8_s2,hc_40_8_s3,hc_40_8_s4⟩
  · exact ⟨hr_40_16,hc_40_16_s0,hc_40_16_s1,hc_40_16_s2,hc_40_16_s3,hc_40_16_s4⟩
  · exact ⟨hr_40_24,hc_40_24_s0,hc_40_24_s1,hc_40_24_s2,hc_40_24_s3,hc_40_24_s4⟩
  · exact ⟨hr_40_32,hc_40_32_s0,hc_40_32_s1,hc_40_32_s2,hc_40_32_s3,hc_40_32_s4⟩
  · exact ⟨hr_48_0,hc_48_0_s0,hc_48_0_s1,hc_48_0_s2,hc_48_0_s3,hc_48_0_s4⟩
  · exact ⟨hr_48_8,hc_48_8_s0,hc_48_8_s1,hc_48_8_s2,hc_48_8_s3,hc_48_8_s4⟩
  · exact ⟨hr_48_16,hc_48_16_s0,hc_48_16_s1,hc_48_16_s2,hc_48_16_s3,hc_48_16_s4⟩
  · exact ⟨hr_48_24,hc_48_24_s0,hc_48_24_s1,hc_48_24_s2,hc_48_24_s3,hc_48_24_s4⟩
  · exact ⟨hr_48_32,hc_48_32_s0,hc_48_32_s1,hc_48_32_s2,hc_48_32_s3,hc_48_32_s4⟩
  · exact ⟨hr_48_48,hc_48_48_s0,hc_48_48_s1,hc_48_48_s2,hc_48_48_s3,hc_48_48_s4⟩
  · exact ⟨hr_48_64,hc_48_64_s0,hc_48_64_s1,hc_48_64_s2,hc_48_64_s3,hc_48_64_s4⟩
  · exact ⟨hr_64_0,hc_64_0_s0,hc_64_0_s1,hc_64_0_s2,hc_64_0_s3,hc_64_0_s4⟩
  · exact ⟨hr_64_16,hc_64_16_s0,hc_64_16_s1,hc_64_16_s2,hc_64_16_s3,hc_64_16_s4⟩
  · exact ⟨hr_64_32,hc_64_32_s0,hc_64_32_s1,hc_64_32_s2,hc_64_32_s3,hc_64_32_s4⟩
  · exact ⟨hr_64_48,hc_64_48_s0,hc_64_48_s1,hc_64_48_s2,hc_64_48_s3,hc_64_48_s4⟩
  · exact ⟨hr_64_64,hc_64_64_s0,hc_64_64_s1,hc_64_64_s2,hc_64_64_s3,hc_64_64_s4⟩

#print axioms site_count
#print axioms sites_distinct
#print axioms all_vertices
end Qutrit.VertexPage31
