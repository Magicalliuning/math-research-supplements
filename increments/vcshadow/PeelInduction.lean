import PeelTests

/-!
# Successive deletion of rank-specific stars

The monochromatic coordinates can change after each deletion.
The proof uses only the tests shattered by the current family.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α γ K : Type*} [DecidableEq α] [Field K]
    {F G : Finset (Finset α)} {Q S : Finset α} {x : α} {μ : F → K}
    {r : Finset α → γ} {c : γ → Finset α → K} {u : γ}

def Solid (G : Finset (Finset α)) (r : Finset α → γ) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, r A = r B

def Peel (F : Finset (Finset α)) (Q : Finset α) (r : Finset α → γ) : Prop :=
  ∀ G ⊆ F, Solid G r ∨ ∃ x ∈ usedPoints G, x ∉ Q ∧ ∃ u, ∀ A ∈ G, x ∈ A → r A = u

theorem Peel.sub (h : Peel F Q r) (hs : G ⊆ F) : Peel G Q r :=
  fun _ hh => h _ (hh.trans hs)

theorem Peel.forget (h : Peel F Q r) : Peel F ∅ r := by
  intro G hg
  rcases h _ hg with hh | ⟨i,hi,_,hp⟩
  · exact Or.inl hh
  exact Or.inr ⟨i,hi,notMem_empty _,hp⟩

def restrictRows (hs : G ⊆ F) (μ : F → K) (A : G) := μ ⟨_,hs A.property⟩

theorem avoid_moment (μ : F → K) (x : α) (S : Finset α) :
    moment (restrictRows (show F.nonMemberSubfamily x ⊆ F from
      fun _ ha => (mem_nonMemberSubfamily.mp ha).1) μ) S =
      moment μ S - moment μ (insert x S) := by
  let G := F.nonMemberSubfamily x
  let g := fun A : Finset α => if h : A ∈ F then
    if S ⊆ A ∧ x ∉ A then μ ⟨A,h⟩ else 0 else 0
  have he : (∑ A : G, g A.val) = ∑ A : F, g A.val := by
    rw [sum_coe_sort G g,sum_coe_sort F g]
    refine sum_subset (show G ⊆ F from fun _ ha => (mem_nonMemberSubfamily.mp ha).1) ?_
    intro A ha hn
    have hx : x ∈ A := by_contra fun hi => hn (mem_nonMemberSubfamily.mpr ⟨ha,hi⟩)
    simp [g,hx]
  apply Eq.trans _ (Eq.trans he _)
  · refine sum_congr rfl ?_
    intro A _
    obtain ⟨ha,hx⟩ := mem_nonMemberSubfamily.mp A.property
    simp only [g,restrictRows,dif_pos ha,hx,not_false_eq_true,and_true]
  unfold moment
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro A _
  by_cases hx : x ∈ A.val <;> simp [g,A.property,hx,insert_subset_iff]

theorem ShatZero.peel (hz : ShatZero μ r c) (hn : TestNZ F r c)
    (hr : ∀ A ∈ F, x ∈ A → r A = u) (hx : x ∈ usedPoints F) :
    ShatZero (restrictRows (show F.nonMemberSubfamily x ⊆ F from
      fun _ ha => (mem_nonMemberSubfamily.mp ha).1) μ) r c := by
  intro S hs
  have hsub : F.nonMemberSubfamily x ⊆ F := fun _ ha => (mem_nonMemberSubfamily.mp ha).1
  change moment (restrictRows hsub (scaled μ r c S)) S = 0
  rw [avoid_moment,hz S (hs.mono_left hsub),scaled_at (u := u)
    (fun A _ ha => hr _ A.property (ha (mem_insert_self _ _))),
    hz.through hn hr hx hs,zero_mul,sub_zero]

variable [Fintype α]

theorem Peel.injective (h : Peel F Q r) (hn : TestNZ F r c)
    (hz : ShatZero μ r c) : μ = 0 := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with he | ⟨B,hB⟩
    · exact funext fun A => (notMem_empty A.val (he ▸ A.property)).elim
    rcases h F Subset.rfl with hh | ⟨x,hx,_,u,hr⟩
    · exact hz.one_color hn (fun A _ => hh _ A.property B hB)
    have hsub : F.nonMemberSubfamily x ⊆ F := fun _ ha => (mem_nonMemberSubfamily.mp ha).1
    have hss : F.nonMemberSubfamily x ⊂ F := by
      obtain ⟨A,ha,hxA⟩ := mem_used.mp hx
      exact ⟨hsub,fun hs => (mem_nonMemberSubfamily.mp (hs ha)).2 hxA⟩
    have hzero := ih _ hss (h.sub hsub)
      (fun A ha S hsh => hn A (hsub ha) S (hsh.mono_left hsub)) (hz.peel hn hr hx)
    refine hz.one_color hn (u := u) ?_
    intro A ha
    apply hr _ A.property
    by_contra hh
    exact ha (congrFun hzero ⟨_,mem_nonMemberSubfamily.mpr ⟨A.property,hh⟩⟩)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.ShatZero.peel
#print axioms VCShadow.FieldProof.Peel.injective
