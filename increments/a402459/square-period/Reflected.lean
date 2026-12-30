import Period

namespace HalfRepeat

theorem even_pair (i j : ℕ) : ∃ z : ℤ, (3:ℤ)^i+3^j=2*z := by
  refine ⟨(3^i+3^j)/2,?_⟩
  have := pow8 i
  have := pow8 j
  omega

theorem low_anti {X i j n : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (hij : i<j) (hj : j≤n)
    (he : back n X i D a b + back n X j D a b=b^2-a^2) : False := by
  have hi := split_low f (show i≤n by omega)
  have hh := split_low f hj
  obtain ⟨z,hz⟩ := even_pair j (j-i)
  apply cross_impossible f.pos f.norm (j-i)
  refine ⟨3^(j-i)*(X%3^i:ℕ)+(X%3^j:ℕ)-z,?_⟩
  have h1 := congrArg (fun r : ℤ => 3^(j-i)*r) hi
  rw [mul_add,←mul_assoc,←pow_add,Nat.sub_add_cancel hij.le] at h1
  linear_combination h1+hh-3^j*he-(b^2-a^2)*hz-z*f.norm

theorem high_anti {X i j n : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (hij : i<j) (hj : j≤2*n)
    (he : front n X i D a + front n X j D a=b^2-a^2) : False := by
  obtain ⟨z,hz⟩ := even_pair (2*n-j) 0
  rw [pow_zero] at hz
  apply cross_impossible f.pos f.norm (j-i)
  apply cancel (j:=2*n-j) (unit_sq f.unit)
  refine ⟨(X/3^i:ℕ)+(X/3^j:ℕ)+z,?_⟩
  unfold front mark at he
  rw [show 2*n-i=(2*n-j)+(j-i) by omega,pow_add] at he
  linear_combination he+(b^2-a^2)*hz+z*f.norm

theorem across_anti {X i j n : ℕ} {D a b : ℤ} (f : Data n X D a b)
    (hn : 3≤n) (hw : (3^n)^2≤3*X) (hy : D∣b*3^n+a) (h : Legal n X)
    (hi : i<n) (hij : i<j) (hj : j<2*n)
    (he : back n X i D a b + front n X j D a=b^2-a^2) : False := by
  have hd := split_low f hi.le
  obtain ⟨z,hz⟩ := even_pair i (i+(2*n-j))
  rw [pow_add] at hz
  have hr : D^2∣((3:ℤ)^(i+(2*n-j))-1)*b^2 := by
    refine ⟨3^i*(X/3^j:ℕ)-(X%3^i:ℕ)+z,?_⟩
    rw [pow_add]
    unfold front mark at he
    linear_combination 3^i*he-hd+(b^2-a^2)*hz+z*f.norm
  have := first_period f hn hw hy h (by omega : 0<i+(2*n-j)) hr
  omega

end HalfRepeat
