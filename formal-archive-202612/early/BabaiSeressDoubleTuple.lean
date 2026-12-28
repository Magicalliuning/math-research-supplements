import BabaiSeressNonabelianDiscrepancies

/-! # Two independent tail tuples from one tuple-matrix certificate -/

namespace BabaiSeressDoubleTuple

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressMarkedKernels
  BabaiSeressConjugacyProfiles BabaiSeressTupleDiscrepancies
  BabaiSeressNonabelianDiscrepancies
open BabaiSeressFivePointAction hiding Alt
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}
  {v : Fin 5 ↪ X} {d : Alt X} {b : Mark} {k : ℕ}

private theorem tuple_row {l : ℕ} (a : Fin l → Alt X) (c : Fin l → ℚ) (z : Alt X)
    (mat : (∑ i, c i • tupleGraph ℚ k (a i))=tupleGraph ℚ k z)
    (f : (Fin k → X) → ℚ) (x : Fin k → X) :
    (∑ i, c i*f (a i • x))=f (z • x) := by
  let Y := Fin k → X
  let row : ((Y × Y) → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun m => ∑ y, m (x,y)*f y
      map_add' := by intro m n; simp only [Pi.add_apply,add_mul,sum_add_distrib]
      map_smul' := by intro r m; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum,RingHom.id_apply] }
  have read (g : Alt X) : row (tupleGraph ℚ k g)=f (g • x) := by
    change (∑ y, (if g • x=y then (1:ℚ) else 0)*f y)=_
    simp [ite_mul]
  simpa only [map_sum,map_smul,read,smul_eq_mul] using congrArg row mat

private theorem tuple_transpose (g : Alt X) (u w : Fin k → X) :
    tupleGraph ℚ k g⁻¹ (u,w)=tupleGraph ℚ k g (w,u) := by
  have eq : g⁻¹ • u=w ↔ g • w=u := by
    constructor
    · intro h; rw [← h,smul_inv_smul]
    · intro h; rw [← h,inv_smul_smul]
  simp only [tupleGraph,eq]

/-- Both tuple entries can be prescribed with the same member of the group
and the prescribed mark. The matrix identity can have arbitrary signed
rational coefficients. -/
theorem pair_transport {H : Type*} [Group H] {l : ℕ}
    (act : H →* Alt X) (mark : H →* Mark) (a : Fin l → H) (c : Fin l → ℚ)
    (z : Alt X) (t : Mark) (marks : ∀ i, mark (a i)=t)
    (mat : (∑ i, c i • tupleGraph ℚ k (act (a i)))=tupleGraph ℚ k z)
    (x y : Fin k → X) :
    ∃ h : H, mark h=t ∧ act h • x=z • x ∧ act h • y=z • y := by
  classical
  let R (s : Mark) (u v : Fin k → X) := ∃ h : H, mark h=s ∧ act h • x=u ∧ act h • y=v
  let P (s : Mark) (u v : Fin k → X) : ℚ := if R s u v then 1 else 0
  have translate (i : Fin l) (u v : Fin k → X) :
      R t (act (a i) • u) v ↔ R 1 u ((act (a i))⁻¹ • v) := by
    constructor
    · rintro ⟨h,hm,hx,hy⟩
      exact ⟨(a i)⁻¹*h,by simp [hm,marks],by simp [mul_smul,hx],by simp [mul_smul,hy]⟩
    · rintro ⟨h,hm,hx,hy⟩
      exact ⟨(a i)*h,by simp [hm,marks],by simp [mul_smul,hx],by simp [mul_smul,hy]⟩
  have back : (∑ i, c i • tupleGraph ℚ k ((act (a i))⁻¹))=tupleGraph ℚ k z⁻¹ := by
    funext p
    rcases p with ⟨u,w⟩
    simpa only [Finset.sum_apply,Pi.smul_apply,tuple_transpose] using congrFun mat (w,u)
  have one : P t (z • x) (z • y)=1 := calc
    _ = ∑ i, c i*P t (act (a i) • x) (z • y) :=
      (tuple_row (fun i => act (a i)) c z mat (fun u => P t u (z • y)) x).symm
    _ = ∑ i, c i*P 1 x ((act (a i))⁻¹ • (z • y)) := by simp only [P,translate]
    _ = P 1 x y := by simpa using tuple_row (fun i => (act (a i))⁻¹) c z⁻¹ back (P 1 x) (z • y)
    _ = 1 := if_pos ⟨1,by simp,by simp,by simp⟩
  by_contra missing
  exact zero_ne_one (α := ℚ) ((if_neg (show ¬R t (z • x) (z • y) from missing)).symm.trans one)

theorem fixes_two_tuples (F : ∀ t : Mark, Certificate S v d b t k)
    (dp : (d,b) ∈ marked v) (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤)
    (x y : Fin k → BabaiSeressIsolatedCycles.Rest v) (a : Mark) :
    ∃ h : sampleGroup F dp four, label v h.val=a ∧
      Short S (letterCost (Fintype.card X) k*(60*Fintype.card X^(2*k))) (action v h.val) ∧
      (∀ j, (action v h.val).val (x j).val=(x j).val) ∧
      ∀ j, (action v h.val).val (y j).val=(y j).val := by
  classical
  let H := sampleGroup F dp four
  let mark := (label v).comp H.subtype
  let act := (action v).comp H.subtype
  let x' : Fin k → X := fun j => (x j).val
  let y' : Fin k → X := fun j => (y j).val
  let T := Set.range (fun p : (t : Mark) × Fin (F t).count => (F p.1).letter dp four p.2)
  let U := (MulAction.stabilizer (Alt X) (x',y')).comap act
  have obtained (t : Mark) : discrepancy b t ∈ U.map mark := by
    let lift (i : Fin (F t).count) : H := ⟨(F t).letter dp four i,
      Subgroup.subset_closure (Set.mem_range.mpr ⟨⟨t,i⟩,rfl⟩ : (F t).letter dp four i∈T)⟩
    obtain ⟨u,um,ux,uy⟩ := pair_transport act mark lift (F t).coeff (pureMark v (discrepancy b t))
      (discrepancy b t) (fun _ => rfl) (F t).matrix x' y'
    have fx : pureMark v (discrepancy b t) • x'=x' := funext (fun j => pureMark_rest v _ (x j))
    have fy : pureMark v (discrepancy b t) • y'=y' := funext (fun j => pureMark_rest v _ (y j))
    exact ⟨u,Prod.ext (ux.trans fx) (uy.trans fy),um⟩
  have onto : U.map mark=⊤ := by
    apply top_unique
    rw [← gen,Subgroup.closure_le]
    rintro _ ⟨t,rfl⟩; exact obtained t
  obtain ⟨u,fix,ua⟩ := (show a∈U.map mark by simp [onto])
  let Y := (Fin k → X) × (Fin k → X)
  let : MulAction H (Mark × Y) :=
    { smul := fun u p => (mark u*p.1,act u • p.2)
      one_smul := fun p => by
        change (mark 1*p.1,act 1 • p.2)=p
        simp only [map_one,one_mul,one_smul,Prod.mk.eta]
      mul_smul := fun u w p => by
        change (mark (u*w)*p.1,act (u*w) • p.2)=(mark u*(mark w*p.1),act u • (act w • p.2))
        simp only [map_mul,mul_assoc,mul_smul] }
  let p : Mark × Y := (1,x',y')
  have generates : Subgroup.closure (H.subtype ⁻¹' T)=⊤ := Subgroup.closure_preimage_eq_top T
  obtain ⟨h,hc,hit⟩ := short_transporter (G := H) generates p u
  change (mark h*1,act h • (x',y'))=(mark u*1,act u • (x',y')) at hit
  have eq : act h • (x',y')=(x',y') := (congrArg Prod.snd hit).trans fix
  have sz : Fintype.card Mark=60 := by rw [card_alternatingGroup,Fintype.card_fin]; decide
  refine ⟨h,(by simpa using congrArg Prod.fst hit : mark h=mark u).trans ua,?_,
    fun j => congrFun (congrArg Prod.fst eq) j,fun j => congrFun (congrArg Prod.snd eq) j⟩
  have cheap : ∀ h∈H.subtype ⁻¹' T, Short S (letterCost (Fintype.card X) k) (act h) := by
    rintro h ⟨⟨t,i⟩,e⟩
    change (F t).letter dp four i=h.val at e
    change Short S _ (action v h.val)
    rw [← e]; exact (F t).short_letter dp four dc i
  have dim : Fintype.card (Mark × Y)=60*Fintype.card X^(2*k) := by
    simp only [Y,Fintype.card_prod,sz,Fintype.card_fun,Fintype.card_fin,two_mul,pow_add]
  rw [dim] at hc
  exact BabaiSeressOrbitQuotients.map_short_word act cheap hc

end BabaiSeressDoubleTuple
