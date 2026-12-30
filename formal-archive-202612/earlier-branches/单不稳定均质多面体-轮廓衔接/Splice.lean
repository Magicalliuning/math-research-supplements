import Traverse

namespace Border
open Shadow Lens Mesh Real
noncomputable section

variable {p : ℕ → P} {n k : ℕ} {z : ℤ} {X : ℝ}

theorem splitSum (f : ℕ → ℝ) (h : k<n) :
    (∑ i ∈ Finset.range n, f i) = (∑ i ∈ Finset.range k, f i)+
      (∑ i ∈ Finset.range (n-1-k), f (n-(i+1)))+f k := by
  have rev : (∑ i ∈ Finset.range (n-1-k), f (n-(i+1))) =
      ∑ j ∈ Finset.range (n-1-k), f (k+1+j) := by
    rw [← Finset.sum_range_reflect (fun j => f (k+1+j))]
    exact Finset.sum_congr rfl fun i hi => congrArg f (by have := Finset.mem_range.mp hi;omega)
  rw [rev,show (∑ i ∈ Finset.range n, f i) =
    ∑ i ∈ Finset.range (k+1+(n-1-k)), f i by rw [show k+1+(n-1-k)=n by omega],
    Finset.sum_range_add,Finset.sum_range_succ]
  ring

theorem mirrorArea (u v : P) : Shadow.turn O (mirror v) (mirror u) = Shadow.turn O u v := by
  simpa only [show mirror O=O by simp [mirror,O]] using reflectTurn O u v

theorem sumArea (p : ℕ → P) (h : k<n) : T p n =
    A (firstArm p) k + A (secondArm p n) (n-1-k) + D p k O := by
  unfold T
  rw [splitSum _ h]
  unfold A firstArm secondArm D
  simp_rw [mirrorArea]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [show n-(i+1)+1=n-i by omega]

theorem sumCost (p : ℕ → P) (z : ℤ) (h : k<n) : M p n 1 (tiltR z) =
    B (-z) (firstArm p) k + B z (secondArm p n) (n-1-k) +
      D p k O*(Lens.linear z (p k)+Lens.linear z (p (k+1))) := by
  have e (u : P) : dot 1 (tiltR z) u = Lens.linear z u := by simp [dot,Lens.linear]
  unfold M
  rw [splitSum _ h]
  unfold B cost firstArm secondArm D
  simp_rw [mirrorArea,e,reflectLinear]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [show n-(i+1)+1=n-i by omega,add_comm (Lens.linear z (p (n-(i+1))))]

theorem marks {i : ℕ} (lo : 0 < i) (hi : i<n) (h : k<n)
    (hit : X = dot 1 (tiltR z) (p i)) : ∃ f : Bool, Mark (-z) X (firstArm p) k f ∧
      Mark z X (secondArm p n) (n-1-k) (!f) := by
  have a : X = Lens.linear z (p i) := by simpa [dot,Lens.linear] using hit
  by_cases t : i≤k
  · refine ⟨true,fun _ => ⟨i,lo,t,?_⟩,by simp [Mark]⟩
    rw [firstArm,reflectLinear,a]
  refine ⟨false,by simp [Mark],fun _ => ⟨n-i,by omega,by omega,?_⟩⟩
  rw [secondArm,show n-(n-i)=i by omega,a]

theorem splice (r : Root p n) (s : Support p n) (h : Cut p n k) (z : ℤ) :
    ∃ X, 1/3 ≤ X ∧ Bounds p n 1 (tiltR z) X ∧
      Nonempty (Boundary k (n-1-k) z X (T p n) (M p n 1 (tiltR z))) := by
  obtain ⟨i,lo,hi,hot,sup⟩ := r.mark s (tiltR z)
  have l := h.bound
  obtain ⟨f,m₁,m₂⟩ := marks (p:=p) (z:=z) lo hi l rfl
  obtain ⟨w,y⟩ := h.steps r
  obtain ⟨a,u,t,j⟩ := w.traverse m₁
  obtain ⟨b,v,q,e⟩ := y.traverse m₂
  have a₁ : mirror (firstArm p k) = p k := flip _
  have a₂ : secondArm p n (n-1-k) = p (k+1) := by unfold secondArm;rw [show n-(n-1-k)=k+1 by omega]
  have g : π < a+b ∧ a+b < 2*π := by
    apply closure t q y.lower
    · intro d
      apply w.strict
      by_contra! zero
      have u0 : firstArm p k=rootV := by rw [Nat.eq_zero_of_le_zero zero];exact w.first
      have neg : (firstArm p k).y < 0 := by
        rw [t.point]
        exact mul_neg_of_pos_of_neg t.pos (below d t.high)
      rw [u0] at neg;exact lt_irrefl _ neg
    · rw [a₁,a₂];exact r.inside k l
    · rw [a₁,a₂,← r.start];exact r.corner 0 (Nat.zero_le _) k l
  have eq : p k = atAngle (-a) u := by rw [← a₁,t.point,reflected]
  have eq' : p (k+1) = atAngle b v := a₂.symm.trans q.point
  obtain ⟨d₁,d₂,c⟩ := r.sideData s k l
  refine ⟨_,hot,sup,⟨⟨a,b,u,v,f,_,_,_,_,j,e,g.1,g.2,disk t.pos eq d₁,disk q.pos eq' d₂,
    ?_,?_,?_,?_,?_⟩⟩⟩
  · rw [← eq,← eq'];exact h.outL.le
  · rw [← eq,← eq'];exact h.outR.le
  · rw [← eq,← eq'];exact c
  · rw [← eq,← eq'];exact sumArea p l
  · rw [← eq,← eq'];exact sumCost p z l

theorem swap {j : ℕ} {t m : ℝ} (w : Boundary k j z X t m) :
    Nonempty (Boundary j k (-z) X t m) := by
  have a : atAngle (-w.b) w.s = mirror (atAngle w.b w.s) := (reflected _ _).symm
  have b : atAngle w.a w.r = mirror (atAngle (-w.a) w.r) := by rw [reflected,neg_neg]
  refine ⟨⟨w.b,w.a,w.s,w.r,!w.flag,w.t₂,w.t₁,w.z₂,w.z₁,
    by rw [neg_neg];exact w.right,by rw [Bool.not_not];exact w.left,
    by rw [add_comm];exact w.low,by rw [add_comm];exact w.high,w.diskR,w.diskL,
    ?_,?_,?_,?_,?_⟩⟩
  · rw [a,b,reflectSlope];exact w.footR
  · rw [a,b,reflectSlope];exact w.footL
  · have e := reflectTurn opposite (atAngle (-w.a) w.r) (atAngle w.b w.s)
    rw [show mirror opposite=opposite by simp [opposite,mirror]] at e
    rw [a,b,e];exact w.support
  · rw [a,b,mirrorArea,add_comm w.t₂];exact w.area
  · rw [a,b,mirrorArea,reflectLinear,reflectLinear,add_comm w.z₂,add_comm (Lens.linear z (atAngle w.b w.s))]
    exact w.moment

theorem Root.arrange (r : Root p n) (s : Support p n) (small : n≤14) :
    ∃ j k, j ≤ k ∧ j+k ≤ 13 ∧ ∃ z : ℤ, ∃ X, 1/3 ≤ X ∧ Bounds p n 1 (tiltR z) X ∧
      Nonempty (Boundary j k (plan j).slope X (T p n) (M p n 1 (tiltR z))) := by
  obtain ⟨j,h⟩ := r.split
  have l := h.bound
  by_cases a : j ≤ n-1-j
  · obtain ⟨X,hx,d,w⟩ := splice r s h (plan j).slope
    exact ⟨j,n-1-j,a,by omega,_,X,hx,d,w⟩
  · obtain ⟨X,hx,d,⟨w⟩⟩ := splice r s h (-(plan (n-1-j)).slope)
    have e := swap w
    rw [neg_neg] at e
    exact ⟨n-1-j,j,by omega,by omega,_,X,hx,d,e⟩

theorem planar {V : Potentials} (pass : test V = true)
    (r : Root p n) (s : Support p n) (small : n≤14) : False := by
  obtain ⟨j,k,le,sz,z,X,hx,d,⟨w⟩⟩ := r.arrange s small
  have hT : 0 < T p n := r.positive O
  let q := X-M p n 1 (tiltR z)/(3*T p n)
  have mom : 3*T p n*q=3*T p n*X-M p n 1 (tiltR z) := by unfold q;field_simp
  have hs : 0 ≤ 4*X-3*q := by
    apply nonneg_of_mul_nonneg_right _ hT
    linarith only [mom,s _ _ _ d]
  exact noBoundary (m:=13) (g:=plan) (V:=V) pass (planPos j).1 (planPos j).2
    le sz w hx hs hT mom

end
end Border
