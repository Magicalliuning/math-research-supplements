import sharpen.Words

noncomputable section
namespace Clone2.Signed
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def commute (U V : Flip H) := ∀ x, U.op (V.op x) = V.op (U.op x)

theorem invisible (g : H) (U T : Flip H) (fix : T.op g = g)
    (anti : ∀ x, T.op (U.op x) = -U.op (T.op x)) :
    ⟪g,U.op g⟫ = 0 := by
  have h := T.iso g (U.op g)
  rw [anti,fix,inner_neg_right] at h
  linarith only [h]

theorem pm (g : H) (U V : Flip H) (h : commute U V) :
    ⟪g,U.op g⟫+⟪g,V.op g⟫-⟪g,U.op (V.op g)⟫ ≤ sqn g := by
  have h₁ := positive ((g-U.op g)-V.op (g-U.op g))
  rw [apart,V.norm,apart,U.norm,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    U.adj,U.adj g (V.op (U.op g)),h (U.op g),U.inv,
    show ⟪g,V.op (U.op g)⟫ = ⟪g,U.op (V.op g)⟫ by rw [h]] at h₁
  linarith only [h₁]

def Flip.neg (U : Flip H) : Flip H where
  op := -U.op
  inv := by intro x; simp [U.inv]
  adj := by intro x y; simp [U.adj]

theorem np (g : H) (U V : Flip H) (h : commute U V) :
    ⟪g,V.op g⟫ + ⟪g,U.op (V.op g)⟫ ≤ sqn g + ⟪g,U.op g⟫ := by
  have a := pm g U.neg V (by intro x; simp [Flip.neg,h x])
  simp only [Flip.neg,LinearMap.neg_apply,inner_neg_right] at a
  linarith only [a]

def loss1 (b v av kv akv w aw cv cu : ℝ) :=
  3623*(b-v)+3291*(b+av)+515*(b+kv)+515*(b-akv)+134*(b-w)+134*(b+aw)+
    332*(b-cv)+332*(b+cu)

theorem charge11 (g : H) (A B C V K W : Flip H)
    (ha : ⟪g,A.op g⟫ = 0) (hb : ⟪g,B.op g⟫ = 0)
    (hv : commute A V) (hk : commute A K) (hw : commute A W)
    (hc : commute C V) (hb' : commute C B) :
    4272 * sqn g ≤ loss1 (sqn g)
      ⟪g,V.op g⟫ ⟪g,A.op (V.op g)⟫ ⟪g,K.op g⟫ ⟪g,A.op (K.op g)⟫
      ⟪g,W.op g⟫ ⟪g,A.op (W.op g)⟫ ⟪g,C.op (V.op g)⟫ ⟪g,C.op (B.op g)⟫ := by
  unfold loss1
  have h := np g K A (fun x => (hk x).symm)
  rw [← hk g] at h
  linarith only [ha,hb,pm g A V hv,h,pm g A W hw,np g C V hc,pm g C B hb']

end Clone2.Signed
