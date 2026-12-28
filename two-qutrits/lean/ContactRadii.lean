import ContactFace
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Contact
open Wave.Witness Wave.Edge
noncomputable section

theorem radius4 : rad 4 t4=1+t4/4 := by
  have h : pairAt 4 t4 := Or.inl ⟨rfl,rfl⟩
  rw [rad,div_eq_iff (denom_pos h).ne',n2,d2,mate,mass_diag]
  norm_num [indices,probe]
  linear_combination -t4*t4_zero/4

theorem radius5 : rad 5 t5=(4+12*t5+10*t5^2)/(4+10*t5+8*t5^2) := by
  have E : t5^3+2*t5^2-4*t5-4=0 := t5_zero
  have hn : n2 5 t5=4+12*t5+10*t5^2 := by
    rw [n2,mass_diag]
    norm_num [probe,indices]
    linear_combination t5*E
  have hd : d2 5 t5=2*t5+2*t5^2 := by
    norm_num [d2,mate,probe,indices]; ring
  rw [rad,hn,hd]
  congr 1
  ring

theorem radius6 : rad 6 2=2 := by
  rw [rad,n2,mass_diag,d2,mate]
  norm_num [indices,probe]

theorem radii :
    rad 4 t4=1+t4/4 ∧ rad 5 t5=(4+12*t5+10*t5^2)/(4+10*t5+8*t5^2) ∧ rad 6 2=2 :=
  ⟨radius4,radius5,radius6⟩

end
end Wave.Contact
#print axioms Wave.Contact.radii

