import Depth

namespace Halin

theorem third (i j : I) (n : i ≠ j) : ∃ k, k ≠ i ∧ k ≠ j := by
  revert i j
  decide

theorem remaining (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (b : C) (m : Primary b) (u : b ≠ base j) (v : b ≠ base k) : b = base i := by
  obtain ⟨w,rfl⟩ := m
  have h : ∀ i j k w : I, i ≠ j → i ≠ k → j ≠ k → w ≠ j → w ≠ k → w = i := by decide
  exact congrArg base (h i j k w ij ik jk (mt (congrArg base) u) (mt (congrArg base) v))

theorem pins {t : Tree} (ht : t ≠ .leaf) {f : Paint}
    (r : Ready (t.inside f) base) (m : ∀ i, MainAt (t.inside f) i)
    {σ : Perm} (s : Ready (t.inside (σ ∘ f)) base)
    (i : I) (p : ∀ j, j ≠ i → MainAt (t.inside (σ ∘ f)) j) :
    ∀ j, σ (base j) = base j := by
  have aux (j k : I) (ji : j ≠ i) (jk : j ≠ k) :
      Primary (σ (base k)) ∧ σ (base k) ≠ base j := by
    obtain ⟨y,d,u⟩ := full ht r (m j) k jk
    have h : (t.inside (σ ∘ f)).arc ((t.inside (σ ∘ f)).p j) (σ (base k)) y :=
      ⟨d,congrArg σ u⟩
    refine ⟨p j ji _ (.inl ⟨y,h⟩),fun e => s.free j y ?_⟩
    rwa [e] at h
  have hi : σ (base i) = base i := by
    obtain ⟨j,ji⟩ := (show ∀ a : I, ∃ b : I, b ≠ a by decide) i
    obtain ⟨k,ki,kj⟩ := third i j (Ne.symm ji)
    exact remaining i j k (Ne.symm ji) ki.symm kj.symm _ (aux j i ji ji).1 (aux j i ji ji).2
      (aux k i ki ki).2
  intro j
  by_cases ji : j = i
  · rwa [ji]
  obtain ⟨k,ki,kj⟩ := third i j (Ne.symm ji)
  exact remaining j i k ji kj.symm ki.symm _ (aux k j ki kj).1
    (by rw [← hi]; exact σ.injective.ne (base_inj.ne ji)) (aux k j ki kj).2

theorem keepLong {t : Tree} {f : Paint} {σ : Perm}
    (fix : ∀ j, σ (base j) = base j) {i j : I}
    (l : Long (t.inside f) base i (base j)) :
    Long (t.inside (σ ∘ f)) base i (base j) := by
  obtain ⟨y,⟨e,u⟩,d⟩ := l
  refine ⟨y,⟨e,(congrArg σ u).trans (fix j)⟩,?_⟩
  rcases d with ⟨z,g,k⟩ | ⟨a,b,c⟩
  · exact .inl ⟨z,g,(congrArg σ k).trans (fix i)⟩
  · exact .inr ⟨a,b,c⟩

def Trial (t : Tree) (f : Paint) (e : Input) := ∃ σ : Perm, Works t (σ ∘ f) e
def Four (t : Tree) (f : Paint) := Trial t f Ezero ∧ Trial t f Eone ∧
  Trial t f Etwo ∧ Trial t f Ethree

theorem tests {t f} (g : Four t f) (i : I) : ∃ e : Input, e.c = base ∧ Trial t f e ∧ OpenRow e i ∧
    ∀ j, j ≠ i → Pressure e j := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert i; decide) with rfl|rfl|rfl
  · exact ⟨Eone,rfl,g.2.1,openEone,pressureEone⟩
  · exact ⟨Etwo,rfl,g.2.2.1,openEtwo,pressureEtwo⟩
  · exact ⟨Ethree,rfl,g.2.2.2,openEthree,pressureEthree⟩

theorem four_strict {t : Tree} (ht : t ≠ .leaf) {f : Paint} (g : Four t f) :
    ∃ ρ : Perm, Strict (t.inside (ρ ∘ f)) := by
  obtain ⟨ρ,w⟩ := g.1
  have r := (joint w rfl).1
  have m := fun i => force w rfl (pressureEzero i)
  refine ⟨ρ,r,Tree.sep ht _,m,?_⟩
  intro i j n l
  obtain ⟨e,eq,⟨τ,v⟩,o,d⟩ := tests g i
  let σ := ρ.symm.trans τ
  have h : Works t (σ ∘ (ρ ∘ f)) e := by
    have h' : σ ∘ (ρ ∘ f) = τ ∘ f := by
      funext x
      simp [σ]
    rw [h']
    exact v
  obtain ⟨s,k⟩ := joint h eq
  have fix := pins ht r m s i (fun a na => force h eq (d a na))
  exact k i _ (base_inj.ne n) (keepLong fix l) (o j n)

theorem four_fixed {t : Tree} (ht : t ≠ .leaf) {f : Paint} (g : Four t f) :
    ∃ u, Fixed t f u := by
  obtain ⟨ρ,r⟩ := four_strict ht g
  refine ⟨ρ.symm ∘ base,fun e => ?_⟩
  obtain ⟨τ,eq,h⟩ := strict_fixed r e
  refine ⟨ρ.trans τ,?_,h⟩
  funext i
  simpa using congrFun eq i

theorem internal_iff {t : Tree} (ht : t ≠ .leaf) (f : Paint) :
    Internal t f ↔ ∃ u, Fixed t f u := by
  constructor
  · intro h
    exact four_fixed ht ⟨h _,h _,h _,h _⟩
  · rintro ⟨u,h⟩ e
    obtain ⟨σ,_,w⟩ := h e
    exact ⟨σ,w⟩

theorem four_iff {t : Tree} (ht : t ≠ .leaf) (f : Paint) :
    Four t f ↔ Internal t f := by
  exact ⟨fun h => (internal_iff ht f).mpr (four_fixed ht h),fun h => ⟨h _,h _,h _,h _⟩⟩

theorem normalized_iff {t : Tree} (ht : t ≠ .leaf) (f : Paint) :
    Internal t f ↔ ∃ ρ : Perm, Strict (t.inside (ρ ∘ f)) := by
  constructor
  · exact fun h => four_strict ht ((four_iff ht f).mpr h)
  · rintro ⟨ρ,r⟩ e
    obtain ⟨τ,_,h⟩ := strict_fixed r e
    exact ⟨ρ.trans τ,h⟩
end Halin
#print axioms Halin.internal_iff
#print axioms Halin.four_iff
#print axioms Halin.normalized_iff
