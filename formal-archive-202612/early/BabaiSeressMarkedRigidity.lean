import BabaiSeressOrbitQuotients

/-!
# 五点标记在正规子群中的提升

已知正规子群内可以短代价实现所有标记值时，检查乘法表和生成元的共轭。
每条失效等式都给出一个原字长有界、标记为恒等的非恒等元素。若这些等式
均成立，则实际群含有一份五点交错群，原子群按标记给出的内自同构共轭它。
-/

namespace BabaiSeressMarkedRigidity

open BabaiSeressDiameterTransfer BabaiSeressMarkedKernels BabaiSeressOrbitQuotients
open scoped Classical

variable {H G : Type*} [Group H] [Group G] {S : Set G}

private theorem propagate (act : H →* G) (mark : H →* Mark) (f : Mark →* G)
    {T : Set H} (gen : Subgroup.closure T=⊤)
    (letters : ∀ h ∈ T, ∀ a, act h*f a*(act h)⁻¹=f (mark h*a*(mark h)⁻¹)) :
    ∀ h a, act h*f a*(act h)⁻¹=f (mark h*a*(mark h)⁻¹) := by
  intro h
  have mem : h∈Subgroup.closure T := gen ▸ Subgroup.mem_top _
  induction mem using Subgroup.closure_induction with
  | mem t ht => exact letters t ht
  | one => simp
  | mul x y _ _ ix iy =>
    intro a
    calc
      _ = act x*(act y*f a*(act y)⁻¹)*(act x)⁻¹ := by simp [mul_assoc]
      _ = f (mark x*(mark y*a*(mark y)⁻¹)*(mark x)⁻¹) := by rw [iy,ix]
      _ = _ := by simp [mul_assoc]
  | inv x _ ih =>
    intro a
    have h := ih ((mark x)⁻¹*a*mark x)
    simp only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] at h
    rw [map_inv,map_inv,inv_inv,inv_inv,← h]
    group

theorem kernel_word_or_normal_copy (act : H →* G) (mark : H →* Mark)
    (faith : ∀ z, act z=1 → mark z=1) (N : Subgroup H) [N.Normal]
    {K R : ℕ} {T : Set H} (gen : Subgroup.closure T=⊤) (letters : ∀ t ∈ T, Short S K (act t))
    (lift : ∀ a, ∃ h ∈ N, mark h=a ∧ Short S R (act h)) :
    (∃ z ∈ N, mark z=1 ∧ act z≠1 ∧ Short S (3*R+2*K) (act z)) ∨
    ∃ f : Mark →* G, Function.Injective f ∧ (∀ a, Short S R (f a)) ∧
      (∀ a, ∃ z ∈ N, mark z=a ∧ act z=f a) ∧
      ∀ h a, act h*f a*(act h)⁻¹=f (mark h*a*(mark h)⁻¹) := by
  classical
  choose r rm hit cost using lift
  by_cases table : ∀ a b, act (r a)*act (r b)=act (r (a*b))
  · let f : Mark →* G := {
      toFun := fun a => act (r a)
      map_one' := by
        have eq := table 1 1
        exact mul_left_cancel (show act (r 1)*act (r 1)=act (r 1)*1 by simpa using eq)
      map_mul' := fun a b => (table a b).symm }
    have inj : Function.Injective f := by
      intro a b eq
      have same : act (r a*(r b)⁻¹)=1 := by rw [map_mul,map_inv,mul_inv_eq_one]; exact eq
      have values := faith _ same
      simpa only [map_mul,map_inv,hit,mul_inv_eq_one] using values
    by_cases good : ∀ t ∈ T, ∀ a, act t*f a*(act t)⁻¹=f (mark t*a*(mark t)⁻¹)
    · exact Or.inr ⟨f,inj,cost,fun a => ⟨r a,rm _,hit _,rfl⟩,propagate act mark f gen good⟩
    · push Not at good
      obtain ⟨t,ht,a,bad⟩ := good
      let b := mark t*a*(mark t)⁻¹
      let z := t*r a*t⁻¹*(r b)⁻¹
      have zm : z∈N := N.mul_mem ((inferInstance : N.Normal).conj_mem _ (rm a) t) (N.inv_mem (rm b))
      have lc := letters t ht
      refine Or.inl ⟨z,zm,by simp [z,b,hit],fun e => bad (mul_inv_eq_one.mp ?_),?_⟩
      · change act t*act (r a)*(act t)⁻¹*(act (r b))⁻¹=1
        simpa only [z,map_mul,map_inv] using e
      · simp only [z,map_mul,map_inv]
        exact short_mono (by omega) (short_mul (short_mul (short_mul lc (cost a)) (short_inv lc)) (short_inv (cost b)))
  · push Not at table
    obtain ⟨a,b,bad⟩ := table
    let z := r a*r b*(r (a*b))⁻¹
    refine Or.inl ⟨z,N.mul_mem (N.mul_mem (rm a) (rm b)) (N.inv_mem (rm _)),by simp [z,hit],
      fun e => bad (mul_inv_eq_one.mp (by simpa only [z,map_mul,map_inv] using e)),?_⟩
    simp only [z,map_mul,map_inv]
    exact short_mono (by omega) (short_mul (short_mul (cost a) (cost b)) (short_inv (cost _)))

open Equiv Equiv.Perm Finset BabaiSeressFivePointAction

/-- In the exact-copy case, any element fixing the marked action commutes
with the copy. Its point stabilizers can therefore force fixed points of a
short involution even where the original local word has no known fixed point. -/
theorem seed_from_point_stabilizers {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}
    (act : H →* Alt X) (mark : H →* Mark) (faith : ∀ z, act z=1 → mark z=1)
    (N : Subgroup H) [N.Normal] {K R : ℕ} {T : Set H} (gen : Subgroup.closure T=⊤)
    (letters : ∀ t ∈ T, Short S K (act t))
    (lift : ∀ a, ∃ h ∈ N, mark h=a ∧ Short S R (act h))
    (A B : Finset X) (dense : Fintype.card X≤16*A.card) (most : 4*Bᶜ.card≤Fintype.card X)
    (factor : ∀ z ∈ N, mark z=1 → ∀ x ∈ B, (act z : Perm X) x=x)
    (distinct : ∀ x ∈ A, ∀ z : H, (act z : Perm X) x≠x → ∃ k : H,
      mark k=1 ∧ (act k : Perm X) x=x ∧ (act k : Perm X) ((act z : Perm X) x)≠(act z : Perm X) x)
    (a : Mark) (an : a≠1) (aa : a*a=1) :
    ∃ w : Alt X, w≠1 ∧ Short S (3*R+2*K) w ∧
      (4*(w : Perm X).support.card≤Fintype.card X ∨
        w*w=1 ∧ 16*(w : Perm X).support.card+Fintype.card X≤16*Fintype.card X) := by
  rcases kernel_word_or_normal_copy act mark faith N gen letters lift with
    ⟨z,zm,one,ne,zc⟩|⟨f,inj,cost,realize,conj⟩
  · refine ⟨act z,ne,zc,Or.inl ((Nat.mul_le_mul_left 4 (card_le_card ?_)).trans most)⟩
    exact fun x hx => mem_compl.mpr (fun h => mem_support.mp hx (factor _ zm one x h))
  · obtain ⟨z,_,_,za⟩ := realize a
    have sub : (f a : Perm X).support⊆Aᶜ := by
      intro x hx
      apply mem_compl.mpr
      intro inA
      obtain ⟨k,kn,kx,ky⟩ := distinct x inA z (by rw [za]; exact mem_support.mp hx)
      have co : act k*f a=f a*act k := by
        apply mul_inv_eq_iff_eq_mul.mp
        simpa [kn] using conj k a
      have eq := congrArg (fun p : Alt X => (p : Perm X) x) co
      change (act k : Perm X) ((f a : Perm X) x)=(f a : Perm X) ((act k : Perm X) x) at eq
      rw [kx,← za] at eq
      exact ky eq
    have cap := card_le_card sub
    have total := card_compl_add_card A
    exact ⟨f a,fun e => an (inj (e.trans (map_one f).symm)),short_mono (by omega) (cost _),
      Or.inr ⟨by rw [← map_mul,aa,map_one],by omega⟩⟩

end BabaiSeressMarkedRigidity

#print axioms BabaiSeressMarkedRigidity.kernel_word_or_normal_copy
#print axioms BabaiSeressMarkedRigidity.seed_from_point_stabilizers
