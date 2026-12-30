import sharpen.Cut
/-! Combine the two endpoint coefficient profiles and the moment identities. -/
noncomputable section
namespace Clone2.Signed
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Endpoint (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  g : H
  X : Flip H
  Y : Flip H
  Z : Flip H
  A : Flip H
  B : Flip H
  C : Flip H
  equalAxes : ⟪Y.op g,B.op g⟫ = ⟪Z.op g,C.op g⟫

structure Mixed (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  g : H
  A : Flip H
  B : Flip H
  C : Flip H
  V : Flip H
  K : Flip H
  W : Flip H
  zeroA : ⟪g,A.op g⟫ = 0
  zeroB : ⟪g,B.op g⟫ = 0
  av : commute A V
  ak : commute A K
  aw : commute A W
  cv : commute C V
  cb : commute C B

def Endpoint.loss (p : Endpoint H) :=
  loss0 (sqn p.g) ⟪p.g,p.Z.op (p.B.op (p.X.op p.g))⟫
    ⟪p.g,p.A.op (p.Y.op (p.C.op p.g))⟫
    ⟪p.g,p.X.op (p.B.op (p.Y.op (p.A.op p.g)))⟫
    ⟪p.g,p.Z.op (p.C.op (p.Y.op (p.B.op p.g)))⟫
    ⟪p.g,p.Z.op (p.C.op (p.Z.op (p.C.op p.g)))⟫

def Mixed.loss (p : Mixed H) :=
  loss1 (sqn p.g) ⟪p.g,p.V.op p.g⟫ ⟪p.g,p.A.op (p.V.op p.g)⟫
    ⟪p.g,p.K.op p.g⟫ ⟪p.g,p.A.op (p.K.op p.g)⟫
    ⟪p.g,p.W.op p.g⟫ ⟪p.g,p.A.op (p.W.op p.g)⟫
    ⟪p.g,p.C.op (p.V.op p.g)⟫ ⟪p.g,p.C.op (p.B.op p.g)⟫

theorem grouped {I : Type} [Fintype I] (a b c w v : I → ℝ)
    (hw : ∀ i, |v i| ≤ w i)
    (ha : ∀ i, |a i-c i| = |a i|-|c i|) (hb : ∀ i, |b i-c i| = |b i|-|c i|)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∑ i, ((1-t)*a i + t*b i)*v i ≤
      (1-t)*(∑ i, |a i| *w i) + t*(∑ i, |b i| *w i) -
      ∑ i,(|c i| *w i-c i*v i) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => term (hw i) ht hu (ha i) (hb i))
  simpa only [add_mul,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using h

/-- Transfer an affine signed comparison. The bare diagonal and all terms
that are already estimated can be included in a pair of scalar offsets. -/
theorem sharpen {I : Type} [Fintype I] (p : Endpoint H) (q : Mixed H)
    (a b c w v : I → ℝ) (u₀ u₁ z : ℝ)
    (hmass : sqn p.g + sqn q.g = 1/2)
    (hw : ∀ i, |v i| ≤ w i)
    (ha : ∀ i, |a i-c i| = |a i|-|c i|) (hb : ∀ i, |b i-c i| = |b i|-|c i|)
    (hc : (∑ i,(|c i| *w i-c i*v i)) = (p.loss+q.loss)/10^12)
    (h₀ : u₀+(∑ i, |a i| *w i) ≤ budget bottom (sqn p.g) (sqn q.g))
    (h₁ : u₁+(∑ i, |b i| *w i) ≤ budget top (sqn p.g) (sqn q.g))
    (hz : z < 4*prior)
    (hs : 4*target ≤ z → ∀ t : ℝ, (prior-target)*t = z/4-target →
      z ≤ (1-t)*u₀+t*u₁+∑ i, ((1-t)*a i+t*b i)*v i) :
    z/4 < 574889663993/10^12 := by
  have h0 : 741*sqn p.g ≤ p.loss := charge00 p.g p.X p.Y p.Z p.A p.B p.C p.equalAxes
  have h1 : 4272*sqn q.g ≤ q.loss :=
    charge11 q.g q.A q.B q.C q.V q.K q.W q.zeroA q.zeroB q.av q.ak q.aw q.cv q.cb
  refine signed_cut (positive _) (positive _) hmass h0 h1 hz ?_
  intro h
  have hg : 0 < prior-target := by norm_num [prior,target]
  let t := (z/4-target)/(prior-target)
  have ht : 0 ≤ t := div_nonneg (by linarith) hg.le
  have hu : t ≤ 1 := (div_le_iff₀ hg).mpr (by linarith)
  have he : (prior-target)*t = z/4-target := mul_div_cancel₀ _ hg.ne'
  have hbnd := grouped a b c w v hw ha hb ht hu
  rw [hc] at hbnd
  have hfinal :
      z ≤ (1-t)*(budget bottom (sqn p.g) (sqn q.g)-(p.loss+q.loss)/10^12)
        + t*(budget top (sqn p.g) (sqn q.g)-(p.loss+q.loss)/10^12) := by
    linarith only [hbnd,hs h t he,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h₁ ht]
  have hmul := mul_le_mul_of_nonneg_left hfinal hg.le
  rwa [mul_add (prior-target),← mul_assoc,← mul_assoc (prior-target) t, he,
    show (prior-target)*(1-t) = prior-z/4 by linarith] at hmul

end Clone2.Signed
