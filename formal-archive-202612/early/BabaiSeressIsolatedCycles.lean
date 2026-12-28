import BabaiSeressSubsetQuotients
import BabaiSeressMatchingAverage
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-!
# 在原生成集内保留指定置换，并排除补集上的循环型

从任意生成集出发，在标记上执行指定动作，同时在补集上避开一个指定
置换型。补集上的一次命中会在重标号下产生第二次命中，故平均得出的
至多一次命中实际上等于零。
-/

namespace BabaiSeressIsolatedCycles

open Equiv Equiv.Perm Function Finset BabaiSeressDiameterTransfer
  BabaiSeressMatchingAverage BabaiSeressJointAverage
open scoped Classical

variable {X P J : Type*} [Fintype X] [DecidableEq X] [Fintype P] [Fintype J]

abbrev Rest (v : P ↪ X) := {x : X // x ∉ univ.map v}

private def joined (v : P ↪ X) (u : J ↪ Rest v) : (P ⊕ J) ↪ X where
  toFun := Sum.elim v (fun j => (u j).val)
  inj' := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (v.injective eq)
    · exact ((u j).2 (mem_map.mpr ⟨i,mem_univ _,eq⟩)).elim
    · exact ((u i).2 (mem_map.mpr ⟨j,mem_univ _,eq.symm⟩)).elim
    · exact congrArg Sum.inr (u.injective (Subtype.ext eq))

omit [Fintype X] [DecidableEq X] in
private theorem preserves_rest {v : P ↪ X} {h : Perm X} {σ : Perm P}
    (onPins : ∀ i, h (v i)=v (σ i)) (x : X) (hx : x ∉ univ.map v) : h x ∉ univ.map v := by
  rintro hy
  obtain ⟨i,_,eq⟩ := mem_map.mp hy
  apply hx
  refine mem_map.mpr ⟨σ.symm i,mem_univ _,h.injective ?_⟩
  simpa only [onPins,Equiv.apply_symm_apply] using eq

private theorem transport {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    {I : Type*} [Fintype I] (room : Fintype.card I+2≤Fintype.card X) (u v : I ↪ X) :
    ∃ h : alternatingGroup X, Short S (Fintype.card X^Fintype.card I) h ∧
      ∀ i, (h : Perm X) (u i)=v i := by
  obtain ⟨g,hit⟩ := tuple_transporter room u v
  obtain ⟨h,cost,same⟩ := short_transporter gen u g
  exact ⟨h,short_mono (by rw [Fintype.card_embedding_eq]; exact Nat.descFactorial_le_pow ..) cost,
    fun i => DFunLike.congr_fun (same.trans hit) i⟩

private def Lift (S : Set (alternatingGroup X)) (v : P ↪ X) (L : ℕ) (h : Perm (Rest v)) : Prop :=
  ∃ a : alternatingGroup X, Short S L a ∧ (∀ i, (a : Perm X) (v i)=v i) ∧
    ∀ x : Rest v, (a : Perm X) x=(h x).val

private theorem lift_mul {S : Set (alternatingGroup X)} {v : P ↪ X}
    {i j : ℕ} {h f : Perm (Rest v)} (hi : Lift S v i h) (hj : Lift S v j f) :
    Lift S v (i+j) (h*f) := by
  obtain ⟨x,xc,xp,xh⟩ := hi
  obtain ⟨y,yc,yp,yf⟩ := hj
  exact ⟨x*y,short_mul xc yc,fun i => (congrArg (x : Perm X) (yp i)).trans (xp i),
    fun z => (congrArg (x : Perm X) (yf z)).trans (xh (f z))⟩

private theorem move_tuple {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : P ↪ X) (space : Fintype.card P+Fintype.card J+2≤Fintype.card X)
    (u w : J ↪ Rest v) : ∃ h : Perm (Rest v),
      Lift S v (Fintype.card X^(Fintype.card P+Fintype.card J)) h ∧ h • u=w := by
  obtain ⟨a,cost,hit⟩ := transport gen (by simpa using space) (joined v u) (joined v w)
  have pin (i) : (a : Perm X) (v i)=v i := hit (.inl i)
  let h := (a : Perm X).subtypePermOfFintype (preserves_rest (σ := 1) pin)
  exact ⟨h,⟨a,by simpa using cost,pin,fun _ => rfl⟩,
    DFunLike.ext _ _ (fun j => Subtype.ext (hit (.inr j)))⟩

omit [Fintype P] in
private theorem miss_pattern {R : Type*} [Fintype R] {W : ℕ → Perm R → Prop} {D : ℕ}
    [Nonempty (J ↪ R)] (one : W 0 1)
    (mul : ∀ {i j a b}, W i a → W j b → W (i+j) (a*b))
    (move : ∀ u w : J ↪ R, ∃ h, W D h ∧ h • u=w) (b : Perm R)
    (τ ρ : Perm J) (ne : ρ≠1) (comm : Commute τ ρ) :
    ∃ h, W (D*(2*Fintype.card (J ↪ R)^2)) h ∧
      ∀ u : J ↪ R, ¬∀ j, (h*b) (u j)=u (τ j) := by
  classical
  let target (u : J ↪ R) := τ.toEmbedding.trans u
  obtain ⟨h,cost,few⟩ := short_at_most_one one mul move (fun u => b • u) target
  refine ⟨h,cost,?_⟩
  intro u hit
  let w := ρ.toEmbedding.trans u
  have first : h • (b • u)=target u := DFunLike.ext _ _ hit
  have second : h • (b • w)=target w := by
    refine DFunLike.ext _ _ (fun j => ?_)
    exact (hit (ρ j)).trans (congrArg u (congrArg (fun f : Perm J => f j) comm.eq))
  apply ne
  have eq : w=u := card_le_one.mp few w (mem_filter.mpr ⟨mem_univ _,second⟩) u
    (mem_filter.mpr ⟨mem_univ _,first⟩)
  exact Equiv.ext (fun j => u.injective (DFunLike.congr_fun eq j))

/-- Only the cardinalities of the prescribed action and the forbidden action
enter the exponent. The two permutations can have unrelated cycle types. -/
theorem prescribed_avoiding {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : P ↪ X) (σ : Perm P) (τ ρ : Perm J) (ne : ρ≠1) (comm : Commute τ ρ)
    (space : Fintype.card P+Fintype.card J+2≤Fintype.card X) :
    ∃ g : alternatingGroup X,
      Short S (Fintype.card X^Fintype.card P+2*Fintype.card X^(Fintype.card P+3*Fintype.card J)) g ∧
      (∀ i, (g : Perm X) (v i)=v (σ i)) ∧
      ∀ u : J ↪ Rest v, ¬∀ j, (g : Perm X) (u j)=(u (τ j)).val := by
  classical
  let n := Fintype.card X
  let k := Fintype.card P
  let d := Fintype.card J
  obtain ⟨a,ac,pin⟩ := transport gen (by omega) v (σ.toEmbedding.trans v)
  let b := (a : Perm X).subtypePermOfFintype (preserves_rest (σ := σ) pin)
  have rc : Fintype.card (Rest v)=n-k := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ univ.map v),Fintype.card_coe,card_map,card_univ]
  have : Nonempty (J ↪ Rest v) := Embedding.nonempty_of_card_le (by
    rw [rc]; dsimp only [n,k]; omega)
  obtain ⟨h,⟨l,lc,lp,lh⟩,avoid⟩ := miss_pattern
    (show Lift S v 0 1 from ⟨1,fun x => by simp,fun _ => rfl,fun _ => rfl⟩)
    (fun hi hj => lift_mul hi hj) (move_tuple gen v space) b τ ρ ne comm
  have ambient : Fintype.card (J ↪ Rest v)≤n^d := by
    rw [Fintype.card_embedding_eq,rc]
    exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  refine ⟨l*a,short_mono ?_ (short_mul lc ac),fun i =>
    (congrArg (l : Perm X) (pin i)).trans (lp (σ i)),fun u bad => avoid u (fun j => ?_)⟩
  · change n^(k+d)*(2*Fintype.card (J ↪ Rest v)^2)+n^k≤n^k+2*n^(k+3*d)
    calc
      _ ≤ n^(k+d)*(2*(n^d)^2)+n^k := by gcongr
      _ = _ := by rw [show k+3*d=(k+d)+d*2 by omega,pow_add n (k+d),pow_mul]; ring
  · apply Subtype.ext
    exact (lh (b (u j))).symm.trans (bad j)

/-- One short word realizes the prescribed action on the pins. On the complement
it leaves at most one set of the specified cardinality invariant. -/
theorem prescribed_few_invariant_sets {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : P ↪ X) (σ : Perm P) (k : ℕ) (space : Fintype.card P+k+2≤Fintype.card X) :
    ∃ (g : alternatingGroup X) (p : Perm (Rest v)),
      Short S (Fintype.card X^Fintype.card P+2*Fintype.card X^(Fintype.card P+3*k)) g ∧
      (∀ i, g.val (v i)=v (σ i)) ∧ (∀ x : Rest v, g.val x=(p x).val) ∧
      (univ.filter (fun A : Set.powersetCard (Rest v) k => p • A=A)).card≤1 := by
  classical
  let n := Fintype.card X
  let m := Fintype.card P
  let R := Rest v
  let Y := Set.powersetCard R k
  let π := Set.powersetCard.mulActionHom_of_embedding (Perm R) R k
  have onto : Function.Surjective π := Set.powersetCard.mulActionHom_of_embedding_surjective _ _
  have rc : Fintype.card R=n-m := by
    rw [show Fintype.card R=Fintype.card (Rest v) from rfl,
      Fintype.card_subtype_compl (fun x => x ∈ univ.map v), Fintype.card_coe, card_map, card_univ]
  have tuple : Nonempty (Fin k ↪ R) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,rc]; dsimp only [m,n]; omega)
  let : Nonempty Y := tuple.map π
  have move (A B : Y) : ∃ h : Perm R, Lift S v (n^(m+k)) h ∧ h • A=B := by
    obtain ⟨u,rfl⟩ := onto A
    obtain ⟨w,rfl⟩ := onto B
    obtain ⟨h,cost,hit⟩ := move_tuple gen v (by simpa using space) u w
    exact ⟨h,by simpa only [Fintype.card_fin] using cost, (π.map_smul h u).symm.trans (congrArg π hit)⟩
  obtain ⟨a,ac,pin⟩ := transport gen (by omega) v (σ.toEmbedding.trans v)
  let b : Perm R := a.val.subtypePermOfFintype (preserves_rest (σ := σ) pin)
  obtain ⟨h,⟨l,lc,lp,lh⟩,few⟩ := short_at_most_one
    (show Lift S v 0 1 from ⟨1,fun x => by simp,fun _ => rfl,fun _ => rfl⟩)
    (fun hi hj => lift_mul hi hj) move (fun A => b • A) id
  have cap : Fintype.card Y≤n^k := calc
    _ ≤ Fintype.card (Fin k ↪ R) := Fintype.card_le_of_surjective π onto
    _ ≤ n^k := by
      rw [Fintype.card_embedding_eq,Fintype.card_fin,rc]
      exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  refine ⟨l*a,h*b,short_mono ?_ (short_mul lc ac),fun i =>
    (congrArg l.val (pin i)).trans (lp (σ i)),fun x => lh (b x),?_⟩
  · change n^(m+k)*(2*Fintype.card Y^2)+n^m≤n^m+2*n^(m+3*k)
    calc
      _ ≤ n^(m+k)*(2*(n^k)^2)+n^m := by gcongr
      _ = _ := by rw [show m+3*k=(m+k)+k*2 by omega,pow_add n (m+k),pow_mul]; ring
  · simpa only [mul_smul,id_eq] using few

/-- A single short word controls the total number of invariant subsets of all
sizes from one through k on the complement of the prescribed action. -/
theorem prescribed_few_invariant_sizes {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : P ↪ X) (σ : Perm P) (k : ℕ) (space : Fintype.card P+k+2≤Fintype.card X) :
    ∃ (g : alternatingGroup X) (p : Perm (Rest v)),
      Short S (Fintype.card X^Fintype.card P+Fintype.card X^(Fintype.card P+3*k)) g ∧
      (∀ i, g.val (v i)=v (σ i)) ∧ (∀ x : Rest v, g.val x=(p x).val) ∧
      (univ.filter (fun z : Σ i : Fin k, Set.powersetCard (Rest v) (i.val+1) => p • z.2=z.2)).card≤2*k := by
  classical
  let n := Fintype.card X
  let m := Fintype.card P
  have rc : Fintype.card (Rest v)=n-m := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ univ.map v), Fintype.card_coe,card_map,card_univ]
  have : Nonempty (Fin k ↪ Rest v) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,rc]; dsimp only [n,m]; omega)
  obtain ⟨a,ac,pin⟩ := transport gen (by omega) v (σ.toEmbedding.trans v)
  let b := a.val.subtypePermOfFintype (preserves_rest (σ := σ) pin)
  obtain ⟨h,⟨l,lc,lp,lh⟩,few⟩ := BabaiSeressSubsetQuotients.short_invariant_sizes
    (show Lift S v 0 1 from ⟨1,fun x => by simp,fun _ => rfl,fun _ => rfl⟩)
    (fun hi hj => lift_mul hi hj) (move_tuple (J := Fin k) gen v (by simpa using space)) b
  have cap : Fintype.card (Fin k ↪ Rest v)≤n^k := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,rc]
    exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  refine ⟨l*a,h*b,short_mono ?_ (short_mul lc ac),fun i =>
    (congrArg l.val (pin i)).trans (lp (σ i)),fun x => lh (b x),few⟩
  · rw [Fintype.card_fin]
    change n^(m+k)*Fintype.card (Fin k ↪ Rest v)^2+n^m≤n^m+n^(m+3*k)
    calc
      _ ≤ n^(m+k)*(n^k)^2+n^m := by gcongr
      _ = _ := by rw [show m+3*k=(m+k)+k*2 by omega,pow_add n (m+k),pow_mul]; ring

private def pair {Y : Type*} (x y : Y) (ne : x≠y) : Fin 2 ↪ Y where
  toFun := ![x,y]
  inj' := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim

theorem unique_two_cycle {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 6≤Fintype.card X) (x y : X) (xy : x≠y) :
    ∃ g : alternatingGroup X, Short S (Fintype.card X^2+2*Fintype.card X^8) g ∧
      (g : Perm X) x=y ∧ (g : Perm X) y=x ∧
      ∀ z : X, ((g : Perm X) z≠z ∧ (g.val^2) z=z) ↔ z=x ∨ z=y := by
  classical
  let v := pair x y xy
  let τ := Equiv.swap (0 : Fin 2) 1
  have t0 : τ 0=1 := swap_apply_left ..
  have t1 : τ 1=0 := swap_apply_right ..
  have tn : τ≠1 := fun eq => (by decide : (1 : Fin 2)≠0)
    (t0.symm.trans (congrArg (fun p : Perm (Fin 2) => p 0) eq))
  obtain ⟨g,cost,pin,avoid⟩ := prescribed_avoiding gen v τ τ τ tn (Commute.refl _)
    (by simpa only [Fintype.card_fin] using room)
  have v0 : v 0=x := rfl
  have v1 : v 1=y := rfl
  have gx : (g : Perm X) x=y := by simpa only [t0,v0,v1] using pin 0
  have gy : (g : Perm X) y=x := by simpa only [t1,v0,v1] using pin 1
  refine ⟨g,by simpa only [Fintype.card_fin] using cost,gx,gy,?_⟩
  intro z
  constructor
  · rintro ⟨nz,square⟩
    by_contra! out
    have notPin : z ∉ univ.map v := by
      rintro inPin
      obtain ⟨i,_,hi⟩ := mem_map.mp inPin
      fin_cases i <;> first | exact out.1 hi.symm | exact out.2 hi.symm
    let z₀ : Rest v := ⟨z,notPin⟩
    let z₁ : Rest v := ⟨g.val z,preserves_rest (σ := τ) pin z notPin⟩
    let u := pair z₀ z₁ (fun h => nz (congrArg Subtype.val h.symm))
    apply avoid u
    intro i
    fin_cases i
    · change g.val z=(u (τ 0)).val
      rw [t0]; rfl
    · change g.val (g.val z)=(u (τ 1)).val
      rw [t1]; exact square
  · rintro (rfl|rfl)
    · exact ⟨gx ▸ xy.symm,by simp [sq,mul_apply,gx,gy]⟩
    · exact ⟨gy ▸ xy,by simp [sq,mul_apply,gy,gx]⟩

/-- A single conjugacy class supplies a star of short witnesses. Two
witnesses whose marked pairs meet in just their center cannot commute. -/
theorem star_of_short_conjugates {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 6≤Fintype.card X) (x y : X) (xy : x≠y) :
    ∃ (g : alternatingGroup X) (a : {z : X // z≠x} → alternatingGroup X),
      Short S (Fintype.card X^2+2*Fintype.card X^8) g ∧
      (∀ z, ∃ h : alternatingGroup X, Short S (Fintype.card X^2) h ∧ a z=h*g*h⁻¹) ∧
      (∀ z, (a z : Perm X) x=z.val ∧ (a z : Perm X) z.val=x) ∧
      (∀ z w, z≠w → ¬Commute (a z) (a w)) := by
  obtain ⟨g,cost,gx,gy,unique⟩ := unique_two_cycle gen room x y xy
  have get (z : {z : X // z≠x}) := transport gen (by simp; omega)
    (pair x y xy) (pair x z.val z.2.symm)
  choose h hc hp using get
  let a (z : {z : X // z≠x}) := h z*g*(h z)⁻¹
  have hx (z) : ((h z : alternatingGroup X) : Perm X) x=x := hp z 0
  have hy (z) : ((h z : alternatingGroup X) : Perm X) y=z.val := hp z 1
  have image (z : {z : X // z≠x}) (v : X) :
      (a z : Perm X) ((h z : Perm X) v)=(h z : Perm X) (g.val v) := by
    simp [a,mul_apply]
  have pins (z) : (a z : Perm X) x=z.val ∧ (a z : Perm X) z.val=x :=
    ⟨(congrArg (a z : Perm X) (hx z).symm).trans ((image z x).trans ((congrArg (h z : Perm X) gx).trans (hy z))),
     (congrArg (a z : Perm X) (hy z).symm).trans ((image z y).trans ((congrArg (h z : Perm X) gy).trans (hx z)))⟩
  refine ⟨g,a,cost,fun z => ⟨h z,by simpa only [Fintype.card_fin] using hc z,rfl⟩,pins,?_⟩
  intro z w diff comm
  have eq (v : X) : (a z : Perm X) ((a w : Perm X) v)=(a w : Perm X) ((a z : Perm X) v) :=
    congrArg (fun f : alternatingGroup X => (f : Perm X) v) comm.eq
  let b := (h w : Perm X).symm z.val
  have back : (h w : Perm X) b=z.val := (h w : Perm X).apply_symm_apply _
  have azx := (pins z).1
  have awx := (pins w).1
  have aww := (pins w).2
  have first : (a w : Perm X) z.val=(a z : Perm X) w.val := by simpa only [azx,awx] using (eq x).symm
  have second : (a w : Perm X) ((a z : Perm X) w.val)=z.val := by simpa only [azx,aww] using (eq w.val).symm
  have moved : g.val b≠b := by
    intro fixed
    have bad := image w b
    rw [fixed,back,first] at bad
    exact w.2 ((a z : Perm X).injective (bad.trans azx.symm))
  have square : (g.val^2) b=b := by
    apply (h w : Perm X).injective
    change (h w : Perm X) (g.val (g.val b))=_
    rw [← image,← image,back,first,second]
  rcases (unique b).mp ⟨moved,square⟩ with bx|by'
  · exact z.2 (back.symm.trans (bx ▸ hx w))
  · exact diff (Subtype.ext (back.symm.trans (by' ▸ hy w)))

end BabaiSeressIsolatedCycles

#print axioms BabaiSeressIsolatedCycles.prescribed_avoiding
#print axioms BabaiSeressIsolatedCycles.unique_two_cycle
#print axioms BabaiSeressIsolatedCycles.star_of_short_conjugates

#print axioms BabaiSeressIsolatedCycles.prescribed_few_invariant_sets

#print axioms BabaiSeressIsolatedCycles.prescribed_few_invariant_sizes
