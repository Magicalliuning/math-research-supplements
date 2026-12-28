import BabaiSeressMatchingAverage
import BabaiSeressTupleCover
import BabaiSeressBrayEven

/-!
# 用少量原生成集的短共轭元覆盖所有点

对不同点的有序对平均，对每个至多占一半的集合，寻找从集合内到集合外
的共轭边。若 `t` 移动至少一半的点，则可以选择 `8B` 个短共轭像，
从指定点依次使用或跳过各项即可遍历全体点，这里 `2^B > n`。
-/

namespace BabaiSeressConjugateCover

open scoped Classical
open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer BabaiSeressShortAverage
  BabaiSeressMatchingAverage BabaiSeressTupleCover

variable {X : Type*} [Fintype X] [DecidableEq X]

private abbrev Pair (X : Type*) := {p : X × X // p.1 ≠ p.2}

local instance : MulAction (alternatingGroup X) (Pair X) where
  smul g p := ⟨((g : Perm X) p.val.1,(g : Perm X) p.val.2),(g : Perm X).injective.ne p.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def asTuple (p : Pair X) : Fin 2 ↪ X where
  toFun := ![p.val.1,p.val.2]
  inj' := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (p.2 eq).elim | exact (p.2 eq.symm).elim

private theorem cut {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card X) (t : alternatingGroup X) (C : Finset X) :
    let n := Fintype.card X
    ∃ h : alternatingGroup X, Short S (2*n^8) h ∧
      (t : Perm X).support.card*(C.card*Cᶜ.card) ≤
        n^2*((C.map ((h*t*h⁻¹ : alternatingGroup X) : Perm X).toEmbedding) \ C).card := by
  classical
  let n := Fintype.card X
  have capacity : Fintype.card (Pair X) ≤ n^2 := by
    simp [Pair,sq,n]
  have : Nonempty (Fin 2 ↪ X) := Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨v⟩ := this
  have : Nonempty (Pair X) := ⟨⟨(v 0,v 1),v.injective.ne (by decide)⟩⟩
  have move (p q : Pair X) : ∃ g : alternatingGroup X, Short S (n^2) g ∧ g • p=q := by
    obtain ⟨u,hit⟩ := tuple_transporter (by simpa using room) (asTuple p) (asTuple q)
    obtain ⟨g,cost,eq⟩ := short_transporter gen p u
    refine ⟨g,short_mono capacity cost,eq.trans (Subtype.ext (Prod.ext ?_ ?_))⟩
    · exact DFunLike.congr_fun hit 0
    · exact DFunLike.congr_fun hit 1
  let p : Perm X := t
  let edge : p.support ↪ Pair X := ⟨fun x => ⟨(x.val,p x.val),(mem_support.mp x.2).symm⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun z : Pair X => z.val.1) eq)⟩
  let A := univ.map edge
  let cross : (↥C × ↥(Cᶜ)) ↪ Pair X := ⟨fun z => ⟨(z.1.val,z.2.val),
      fun e => (mem_compl.mp z.2.2) ((show z.1.val=z.2.val from e) ▸ z.1.2)⟩,
    fun _ _ eq => Prod.ext (Subtype.ext (congrArg (fun z : Pair X => z.val.1) eq))
      (Subtype.ext (congrArg (fun z : Pair X => z.val.2) eq))⟩
  let B := univ.map cross
  have cardA : A.card=p.support.card := by simp [A]
  have cardB : B.card=C.card*Cᶜ.card := by
    simp only [B,card_map,card_univ,Fintype.card_prod,Fintype.card_coe]
  obtain ⟨h,cost,small⟩ := short_overlap (show Short S 0 1 from fun x => by simp)
    (fun a b => short_mul a b) move A Bᶜ
  let f : Perm X := h
  let d : Perm X := (h*t*h⁻¹ : alternatingGroup X)
  let Z := A.filter (fun x => h • x ∈ B)
  have sum : Z.card+(A.filter (fun x => h • x ∈ Bᶜ)).card=A.card := by
    simpa only [Z,mem_compl] using A.card_filter_add_card_filter_not (fun x => h • x ∈ B)
  have gain : A.card*B.card ≤ Fintype.card (Pair X)*Z.card := by
    have whole := card_compl_add_card B
    have eq := congrArg (fun a => Fintype.card (Pair X)*a) sum
    have eq' := congrArg (fun a => A.card*a) whole
    nlinarith only [small,eq,eq']
  have ends : Z.card ≤ ((C.map d.toEmbedding) \ C).card := by
    apply Finset.card_le_card_of_injOn (fun x : Pair X => f x.val.2)
    · intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp ha
      obtain ⟨z,_,eq⟩ := mem_map.mp hb
      have src : z.1.val=f y.val := congrArg (fun e : Pair X => e.val.1) eq
      have dst : z.2.val=f (p y.val) := congrArg (fun e : Pair X => e.val.2) eq
      have outside : f (p y.val) ∉ C := dst ▸ mem_compl.mp z.2.2
      refine mem_sdiff.mpr ⟨mem_map.mpr ⟨f y.val,src ▸ z.1.2,?_⟩,outside⟩
      change f (p (f⁻¹ (f y.val)))=f (p y.val)
      simp
    · intro x hx y hy eq
      obtain ⟨a,_,rfl⟩ := mem_map.mp (mem_filter.mp hx).1
      obtain ⟨b,_,rfl⟩ := mem_map.mp (mem_filter.mp hy).1
      exact congrArg edge (Subtype.ext (p.injective (f.injective eq)))
  refine ⟨h,short_mono ?_ cost,?_⟩
  · calc
      _ ≤ n^2*(2*(n^2)^3) := by gcongr
      _ = _ := by ring
  · rw [cardA,cardB] at gain
    exact gain.trans (Nat.mul_le_mul capacity ends)

theorem short_conjugate_cover {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card X) (t : alternatingGroup X)
    (moved : Fintype.card X ≤ 2*(t : Perm X).support.card) (x₀ : X)
    {B : ℕ} (bits : Fintype.card X < 2^B) :
    let n := Fintype.card X
    let I := {h : alternatingGroup X // Short S (2*n^8) h}
    let p (h : I) : Perm X := (h.val*t*h.val⁻¹ : alternatingGroup X)
    ∃ w : List I, w.length ≤ 8*B ∧ endpoints p x₀ w=univ := by
  classical
  let n := Fintype.card X
  apply cover_of_overlap
  · intro C small
    obtain ⟨h,cost,esc⟩ := cut gen room t C
    let d : Perm X := (h*t*h⁻¹ : alternatingGroup X)
    refine ⟨⟨h,cost⟩,?_⟩
    have cap := card_compl_add_card C
    have half : n ≤ 2*Cᶜ.card := by dsimp [n]; omega
    have ls := Nat.mul_le_mul moved half
    let D := (C.map d.toEmbedding) \ C
    have growth : C.card ≤ 4*D.card := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<n^2 by dsimp [n]; positivity)
      change (t : Perm X).support.card*(C.card*Cᶜ.card) ≤ n^2*D.card at esc
      change n*n ≤ _ at ls
      nlinarith only [Nat.mul_le_mul_right C.card ls,Nat.mul_le_mul_left 4 esc]
    have split := card_sdiff_add_card_inter (C.map d.toEmbedding) C
    rw [card_map,inter_comm] at split
    change 4*(C ∩ C.map d.toEmbedding).card ≤ 3*C.card
    dsimp [D] at growth
    omega
  · exact bits

omit [Fintype X] in
private theorem fixed_on_cover {I : Type*} (p : I → Perm X) (x₀ : X) (w : List I)
    (u : Perm X) (marked : u x₀=x₀) (cent : ∀ i ∈ w, Commute u (p i)) :
    ∀ x ∈ endpoints p x₀ w, u x=x := by
  induction w with
  | nil => simpa [endpoints] using marked
  | cons i w ih =>
    intro x hx
    have prev := ih (fun j hj => cent j (List.mem_cons_of_mem _ hj))
    rcases mem_union.mp hx with old|new
    · exact prev x old
    · obtain ⟨y,hy,rfl⟩ := mem_map.mp new
      have step := congrArg (fun g : Perm X => g y) (cent i (List.mem_cons_self ..)).eq
      exact step.trans (congrArg (p i) (prev y hy))

/-- One short conjugate breaks commutation for a positive fraction (of
order `1/log n`) of any family fixing a common point. -/
theorem many_noncommuting {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card X) (t : alternatingGroup X)
    (moved : Fintype.card X ≤ 2*(t : Perm X).support.card) (x₀ : X)
    {B : ℕ} (bits : Fintype.card X < 2^B) (U : Finset (alternatingGroup X))
    (marked : ∀ u ∈ U, u≠1 ∧ (u : Perm X) x₀=x₀) :
    ∃ h : alternatingGroup X, Short S (2*Fintype.card X^8) h ∧
      U.card ≤ 8*B*(U.filter fun u => ¬Commute u (h*t*h⁻¹)).card := by
  classical
  let I := {h : alternatingGroup X // Short S (2*Fintype.card X^8) h}
  let p (h : I) : Perm X := (h.val*t*h.val⁻¹ : alternatingGroup X)
  obtain ⟨w,len,cover⟩ := short_conjugate_cover gen room t moved x₀ bits
  let bad (h : I) := U.filter (fun u => ¬Commute u (h.val*t*h.val⁻¹))
  have all : U ⊆ w.toFinset.biUnion bad := by
    intro u hu
    by_contra miss
    have central (i : I) (hi : i ∈ w) : Commute (u : Perm X) (p i) := by
      have c : Commute u (i.val*t*i.val⁻¹) := by
        by_contra fail
        exact miss (mem_biUnion.mpr ⟨i,List.mem_toFinset.mpr hi,mem_filter.mpr ⟨hu,fail⟩⟩)
      exact congrArg Subtype.val c.eq
    have fixed := fixed_on_cover p x₀ w (u : Perm X) (marked u hu).2 central
    rw [show endpoints p x₀ w=univ from cover] at fixed
    exact (marked u hu).1 (Subtype.ext (Equiv.ext (fun x => fixed x (mem_univ x))))
  by_cases hw : w.toFinset.Nonempty
  · obtain ⟨h,_,best⟩ := w.toFinset.exists_max_image (fun i => (bad i).card) hw
    refine ⟨h.val,h.2,?_⟩
    calc
      U.card ≤ (w.toFinset.biUnion bad).card := card_le_card all
      _ ≤ ∑ i ∈ w.toFinset, (bad i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ w.toFinset, (bad h).card := sum_le_sum (fun i hi => best i hi)
      _ = w.toFinset.card*(bad h).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (w.toFinset_card_le.trans len)
  · have zero : U=∅ := by simpa [not_nonempty_iff_eq_empty.mp hw] using all
    exact ⟨1,fun x => by simp,by simp [zero]⟩

/-- One prescribed edge of a conjugate suffices when the input family has
a common fixed point and each of its members has few fixed points. -/
theorem escape_from_common_pin {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card X) (t : alternatingGroup X) (x₀ : X)
    (moved : (t : Perm X) x₀≠x₀) (F : ℕ) (U : Finset (alternatingGroup X))
    (mark : ∀ u ∈ U, (u : Perm X) x₀=x₀)
    (few : ∀ u ∈ U, Fintype.card {x : X // (u : Perm X) x=x} ≤ F) :
    ∃ (h : alternatingGroup X) (y : X), Short S (Fintype.card X^2) h ∧
      (h : Perm X) x₀=x₀ ∧ ((h*t*h⁻¹ : alternatingGroup X) : Perm X) x₀=y ∧ y≠x₀ ∧
      (Fintype.card X-1)*(U.filter fun u : alternatingGroup X => (u : Perm X) y=y).card ≤ U.card*(F-1) ∧
      (Fintype.card X-1)*(U.filter fun u => Commute u (h*t*h⁻¹)).card ≤ U.card*(F-1) := by
  classical
  let J := (univ : Finset X).erase x₀
  let C (y : X) := U.filter (fun u : alternatingGroup X => (u : Perm X) y=y)
  have size : J.card=Fintype.card X-1 := by simp [J]
  have row (u : alternatingGroup X) (hu : u ∈ U) :
      (J.filter (fun x : X => (u : Perm X) x=x)).card ≤ F-1 := by
    let D := univ.filter (fun x : X => (u : Perm X) x=x)
    have eq : J.filter (fun x : X => (u : Perm X) x=x)=D.erase x₀ := by
      ext x; simp [J,D]
    have contains : x₀ ∈ D := mem_filter.mpr ⟨mem_univ _,mark u hu⟩
    have bound : D.card ≤ F := by simpa only [Fintype.card_subtype,D] using few u hu
    rw [eq,card_erase_of_mem contains]; omega
  have total : ∑ y ∈ J, (C y).card ≤ U.card*(F-1) := by
    calc
      _ = ∑ u ∈ U, (J.filter fun x : X => (u : Perm X) x=x).card := by
        simp only [C,Finset.card_filter]
        rw [sum_comm]
      _ ≤ ∑ _u ∈ U, (F-1) := sum_le_sum row
      _ = _ := by simp
  obtain ⟨y,hy,best⟩ := J.exists_min_image (fun y => (C y).card) (card_pos.mp (by omega))
  have low : J.card*(C y).card ≤ ∑ z ∈ J, (C z).card := by
    simpa using sum_le_sum (s := J) (fun z hz => best z hz)
  let a : Pair X := ⟨(x₀,(t : Perm X) x₀),moved.symm⟩
  let b : Pair X := ⟨(x₀,y),(ne_of_mem_erase hy).symm⟩
  obtain ⟨g,eq⟩ := tuple_transporter (by simpa using room) (asTuple a) (asTuple b)
  obtain ⟨h,hc,hit⟩ := short_transporter gen (x₀,(t : Perm X) x₀) g
  have at₁ : (h : Perm X) x₀=x₀ := (congrArg Prod.fst hit).trans (DFunLike.congr_fun eq 0)
  have at₂ : (h : Perm X) ((t : Perm X) x₀)=y := (congrArg Prod.snd hit).trans (DFunLike.congr_fun eq 1)
  let d := h*t*h⁻¹
  have dy : (d : Perm X) x₀=y := by
    have inv : (h : Perm X)⁻¹ x₀=x₀ := (h : Perm X).injective (((h : Perm X).apply_symm_apply _).trans at₁.symm)
    change (h : Perm X) ((t : Perm X) ((h : Perm X)⁻¹ x₀))=y
    rwa [inv]
  have sub : U.filter (fun u => Commute u d) ⊆ C y := by
    intro u hu
    obtain ⟨uU,comm⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨uU,?_⟩
    have e := congrArg (fun z : alternatingGroup X => (z : Perm X) x₀) comm.eq
    change (u : Perm X) ((d : Perm X) x₀)=(d : Perm X) ((u : Perm X) x₀) at e
    simpa only [dy,mark u uU] using e
  rw [size] at low
  exact ⟨h,y,by simpa [sq] using hc,at₁,dy,ne_of_mem_erase hy,low.trans total,
    (Nat.mul_le_mul_left _ (card_le_card sub)).trans (low.trans total)⟩

/-- The sparse centralizer family and the escaping conjugate are obtained
in the same original generating set. -/
theorem escape_for_arbitrary_generators {n F k : ℕ} {S : Set (alternatingGroup (Fin n))}
    (gen : Subgroup.closure S=⊤) (hn : 5≤n) (below : F^2<n)
    (enough : 2*(k+1)+2+F<n) (room : 2*(k+1)+6≤n) :
    let L := (2*n^3+2*n^(2*(k+1)+4))*n
    (∃ w : alternatingGroup (Fin n), w≠1 ∧ Short S L w ∧
      F<Fintype.card {x : Fin n // (w : Perm (Fin n)) x=x}) ∨
    ∃ (t h : alternatingGroup (Fin n)) (x₀ : Fin n) (U : Finset (alternatingGroup (Fin n))),
      t≠1 ∧ t*t=1 ∧ Short S (n^3) t ∧ Short S (n^2) h ∧
      ((h*t*h⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n)) x₀ ∉
        ({x₀,(t : Perm (Fin n)) x₀} : Finset (Fin n)) ∧ n^k ≤ U.card*F^k ∧
      (∀ u ∈ U, u≠1 ∧ u*u=1 ∧ Short S L u ∧ Commute t u ∧ (u : Perm (Fin n)) x₀=x₀) ∧
      (n-1)*(U.filter fun u => Commute u (h*t*h⁻¹)).card ≤ U.card*(F-1) := by
  classical
  rcases BabaiSeressBrayEven.many_from_arbitrary_generators gen hn below enough room with
    large|⟨t,x₀,U,ne,tt,tc,moved,count,family⟩
  · exact Or.inl large
  by_cases small : ∀ u ∈ U, Fintype.card {x : Fin n // (u : Perm (Fin n)) x=x} ≤ F
  · obtain ⟨h,y,hc,_,dy,yx,fixBound,escape⟩ := escape_from_common_pin gen (by simp; omega) t x₀ moved F U
      (fun u hu => (family u hu).2.2.2.2) small
    have yt : y≠(t : Perm (Fin n)) x₀ := by
      rintro rfl
      have all : U.filter (fun u : alternatingGroup (Fin n) => (u : Perm (Fin n)) ((t : Perm (Fin n)) x₀)=(t : Perm (Fin n)) x₀)=U := by
        apply filter_true_of_mem
        intro u hu
        obtain ⟨_,_,_,comm,fix⟩ := family u hu
        exact (congrArg (fun g : alternatingGroup (Fin n) => (g : Perm (Fin n)) x₀) comm.eq.symm).trans
          (congrArg (t : Perm (Fin n)) fix)
      rw [Fintype.card_fin,all,Nat.mul_comm] at fixBound
      have cardU : 0<U.card := by
        by_contra! z
        have zero : U.card=0 := by omega
        rw [zero,zero_mul] at count
        exact (Nat.not_lt_of_ge count) (pow_pos (by omega) _)
      have lt : F-1<n-1 := by omega
      exact (Nat.not_lt_of_ge fixBound) (Nat.mul_lt_mul_of_pos_left lt cardU)
    exact Or.inr ⟨t,h,x₀,U,ne,tt,tc,by simpa using hc,by simpa only [dy,mem_insert,mem_singleton,not_or] using And.intro yx yt,
      count,family,by simpa using escape⟩
  · push Not at small
    obtain ⟨u,hu,many⟩ := small
    exact Or.inl ⟨u,(family u hu).1,(family u hu).2.2.1,many⟩

end BabaiSeressConjugateCover

#print axioms BabaiSeressConjugateCover.short_conjugate_cover
#print axioms BabaiSeressConjugateCover.many_noncommuting
#print axioms BabaiSeressConjugateCover.escape_from_common_pin
#print axioms BabaiSeressConjugateCover.escape_for_arbitrary_generators
