import TripleField

/-!
# One period equality exactly characterizes integration
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy
namespace QuquintIntegrate
variable {A : Type*} [AddCommGroup A] {S : F2 → F2 → F2 → F2 → A}

lemma coboundary (z : F2 → A) (i : F2) :
    Lift (third z 0 i) (fun x => diff z i x - diff z i 0) := by
  intro x y
  simp only [third,diff,zero_add]
  rw [add_comm y x]
  abel

theorem necessary (z : F2 → A) :
    periodSum (third z) e f = periodSum (third z) f e := by
  have h := coherent_third z
  rw [period_eq h (coboundary z e),period_eq h (coboundary z f)]
  have he := congrFun (diff_comm z e f) 0
  simpa only [diff,zero_add] using congrArg (fun v => -((5:ℕ) • v)) he

lemma recoverStep (hs : Coherent S) {b z : F2 → A} {i : F2} {c : A}
    (hb : Lift (S 0 i) b) (hz : ∀ x, z (x+i) = z x + (b x-c)) :
    ∀ x v w, third z x i v w = S x i v w := by
  have he : diff z i = fun x => b x - c := by
    funext x
    rw [diff,hz]; abel
  have h2 (v) : diff (diff z i) v = fun x => b v + S 0 i v x := by
    funext x
    rw [he,diff]
    rw [hb,hs.last 0 i x v]
    abel
  intro x v w
  rw [third,h2,diff]
  rw [hs.coc 0 i v x w,zero_add]
  abel

lemma step_first (hs : Coherent S) (x u v w t) :
    S x (u+t) v w = S x u v w + S (x+u) t v w := by
  rw [hs.swap x (u+t),hs.last x v (u+t),hs.coc,
    hs.last x v w u,hs.last (x+u) v w t,hs.swap x v u,hs.swap (x+u) v t]

theorem sufficient (div : DivFive A) (hs : Coherent S) (hp : periodSum S e f = periodSum S f e) :
    ∃ z : F2 → A, S = third z := by
  obtain ⟨a,ha⟩ := liftPair div hs e
  obtain ⟨b,hb⟩ := liftPair div hs f
  rw [period_eq hs ha,period_eq hs hb,neg_inj] at hp
  let g := fun x : F2 => a x + (x 1).val • (b e - a f)
  have hg : Lift (S 0 e) g := adjust ha _ (by rw [smul_sub,hp,sub_self])
  have agree : g f = b e := by
    change a f + (1:ℕ) • (b e - a f) = _
    rw [one_smul]; abel
  have curl : Flat g b e f := by
    intro x
    rw [hb x e,hg x f,agree, hs.last 0 f x e,hs.swap 0 f e,hs.last 0 e f x]
    abel
  obtain ⟨z,r,s,_,h₁,h₂⟩ := integrate div curl
  refine ⟨z,?_⟩
  have ge := recoverStep hs hg h₁
  have gf := recoverStep hs hb h₂
  have ht := coherent_third z
  have aux (u) : ∀ x v w, S x u v w = third z x u v w := by
    refine generate (fun u => ∀ x v w, S x u v w = third z x u v w) ?_ ?_ ?_ u
    · intro x v w
      rw [hs.swap x 0 v,hs.last x v 0,vanishes hs, ht.swap x 0 v,ht.last x v 0,vanishes ht]
    · intro y h x v w
      rw [step_first hs, step_first ht, h,ge]
    · intro y h x v w
      rw [step_first hs, step_first ht, h,gf]
  exact funext fun x => funext fun u => funext fun v => funext fun w => aux u x v w

theorem criterion (div : DivFive A) :
    (∃ z : F2 → A, S = third z) ↔ Coherent S ∧ periodSum S e f = periodSum S f e := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨coherent_third z,necessary z⟩
  · exact fun h => sufficient div h.1 h.2

theorem angles : DivFive Real.Angle := by
  intro x
  refine ⟨((x.toReal/5:ℝ):Real.Angle),?_⟩
  rw [← Real.Angle.coe_nsmul,nsmul_eq_mul]
  norm_num
  rw [show 5 * (x.toReal/5) = x.toReal by ring,Real.Angle.coe_toReal]

end QuquintIntegrate
