import CoreMinor
import Twirl
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def count1 (t i : I3) : ℕ := if i=t then 1 else 0
def count3 (t i j k : I3) := count1 t i+count1 t j+count1 t k
theorem digit_counts : ∀ i j k : I3, freq i+freq j+freq k =
    count3 1 i j k+5*count3 2 i j k ∧ count3 0 i j k+count3 1 i j k+count3 2 i j k=3 :=
    by decide +kernel
theorem digits_match {i j k r s t : I3} (h : freq i+freq j+freq k=freq r+freq s+freq t) :
    count3 0 i j k=count3 0 r s t ∧ count3 1 i j k=count3 1 r s t ∧
    count3 2 i j k=count3 2 r s t := by
  have ai := digit_counts i j k
  have ar := digit_counts r s t
  omega
theorem three_pow (D : Shape) (i j k : I3) :
    D i*D j*D k = D 0 ^ count3 0 i j k * D 1 ^ count3 1 i j k * D 2 ^ count3 2 i j k := by
  have he (v : I3) :
      D v = D 0 ^ count1 0 v * D 1 ^ count1 1 v * D 2 ^ count1 2 v := by
    fin_cases v <;> simp [count1]
  conv_lhs => rw [he i]; arg 1; arg 2; rw [he j]
  conv_lhs => arg 2; rw [he k]
  simp only [count3,pow_add]
  ring
theorem three_match (D : Shape) {i j k r s t : I3}
    (h : freq i+freq j+freq k=freq r+freq s+freq t) :
    D i*D j*D k = D r*D s*D t := by
  obtain ⟨u,v,w⟩ := digits_match h
  rw [three_pow,three_pow D r,u,v,w]
theorem freq_skip : ∀ b c : I3, eps b c ≠ 0 → freq (skip b c) + freq b + freq c = 6 := by
  decide +kernel
theorem freq_ax (q : Bool) (i j : I3) : degree (ax q i j) = freq i + freq j := by
  cases q <;> simp [degree,ax,add_comm]
theorem neutral (q : Bool) (p : Oct) :
    charge (edgeA q p) + charge (edgeB q p) =
      charge (edgeA false p)+charge (edgeB false p) := by
  simp only [edgeA,edgeB,Xc,charge,freq_ax]
theorem matched {q : Bool} {b c v w g i h j : I3} (e : eps b c * eps v w ≠ 0)
    (m : charge (Xc (ax q g b) (ax q i v)) + charge (Xc (ax q h c) (ax q j w))=0) :
    freq (skip b c)+freq i+freq j=freq (skip v w)+freq g+freq h := by
  have e1 := freq_skip b c (left_ne_zero_of_mul e)
  have e2 := freq_skip v w (right_ne_zero_of_mul e)
  simp only [charge,freq_ax,Nat.cast_add] at m
  omega
def Dgood (D : Z3) := ∀ i, 0 ≤ D i
theorem in_digits {D : Z3} (h : D ∈ triples) : Dgood D := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  have he : ∀ t ∈ digits, (0:ℤ) ≤ t := by decide +kernel
  have ht := he c (List.mem_filter.mp hc).1
  intro i
  unfold three
  split
  · exact he a ha
  split
  · exact he b hb
  exact ht

end
end Wave.SOS

#print axioms Wave.SOS.matched
#print axioms Wave.SOS.in_digits
