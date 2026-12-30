import VertexPage30
import VertexPage31

/-! All rank-3 vertices, with distinct sites and a check that every
scheduled square has its four corners and that the required elementary
cell test passes. No square PSD claim is made in this module. -/
noncomputable section
namespace Qutrit.Rank3Vertices
open Qutrit.BernsteinCore Qutrit.VertexPage30
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def convert (v : VertexPage31.Vertex) : Vertex := ⟨v.pos,v.r,v.s0,v.s1,v.s2,v.s3,v.s4⟩
def vertices := page ++ VertexPage31.page.map convert
def sites := vertices.map Vertex.pos

theorem verified (v : Vertex) (hv : v ∈ vertices) : Valid v := by
  rcases List.mem_append.mp hv with h|h
  · exact all_vertices v h
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact VertexPage31.all_vertices w hw

theorem size : sites.length = 33 := rfl
theorem distinct : sites.Nodup := by decide

def cells : List (Nat × Nat × Nat) :=
  [(16, 16, 8), (24, 8, 8), (24, 16, 8), (24, 24, 8), (28, 0, 4), (28, 4, 4), (32, 0, 8), (32, 8, 8), (32, 16, 8), (32, 24, 8), (32, 32, 16), (40, 0, 8), (40, 8, 8), (40, 16, 8), (40, 24, 8), (48, 0, 16), (48, 16, 16), (48, 32, 16), (48, 48, 16)]

theorem square_count : cells.length = 19 := rfl

def endpoints (a c h : Nat) : List (Nat × Nat) :=
  [(a,c),(a,c+h),(a+h,c),(a+h,c+h)]

def bounds : Bool :=
  cells.all fun (a,c,h) =>
    Nat.ble 1 h && Nat.ble (a+h) 64 && Nat.ble (c+h) 64 &&
      (endpoints a c h).all fun p => sites.contains p

theorem bounds_checked : bounds = true := Eq.refl _

theorem endpoint_witness {a c h : Nat} (hs : (a,c,h) ∈ cells)
    {p : Nat × Nat} (hp : p ∈ endpoints a c h) :
    1 ≤ h ∧ a+h ≤ 64 ∧ c+h ≤ 64 ∧ ∃ v ∈ vertices, v.pos = p ∧ Valid v := by
  have hh := List.all_eq_true.mp bounds_checked (a,c,h) hs
  simp only [Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,List.contains_iff_mem] at hh
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hh
  obtain ⟨v,hv,hp'⟩ := List.mem_map.mp (h₄ p hp)
  exact ⟨h₁,h₂,h₃,v,hv,hp',verified v hv⟩

def cover : Bool :=
  (listRange 64).all fun i => (listRange 64).all fun j =>
    if Nat.ble j i && Nat.ble (180*64*64) (820*((i+1)*(i+1)+(j+1)*(j+1))) &&
        Nat.ble (333*(i*i+j*j)) (667*64*64) then
      cells.any fun (a,c,h) => Nat.ble a i && Nat.blt i (a+h) && Nat.ble c j && Nat.blt j (c+h)
    else true

theorem cover_checked : cover = true := Eq.refl _

#print axioms verified
#print axioms size
#print axioms distinct
#print axioms square_count
#print axioms endpoint_witness
#print axioms cover_checked
end Qutrit.Rank3Vertices
