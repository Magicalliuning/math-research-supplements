import Columns
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

namespace Words6

abbrev Fam := Finset Mask

def digit (S : Fam) (u : ℕ) (m : Mask) := 2*u + if m ∈ S then 1 else 0
def grade (S : Fam) (l : List Mask) := l.foldl (digit S) 0

def Canonical (S : Fam) (l : List Mask) :=
  ∀ p : Label, grade (S.image (rename p)) l ≤ grade S l

theorem strict_tail (S T : Fam) (l : List Mask) {a b : ℕ} (lt : a < b) :
    l.foldl (digit S) a < l.foldl (digit T) b := by
  induction l generalizing a b with
  | nil => exact lt
  | cons m ms ih =>
    apply ih
    unfold digit
    split_ifs <;> omega

theorem strict_pre (S T : Fam) (l : List Mask) {a b : ℕ} (le : a ≤ b)
    (sub : ∀ x ∈ l, x ∈ S → x ∈ T)
    (extra : ∃ x ∈ l, x ∈ T ∧ x ∉ S) :
    l.foldl (digit S) a < l.foldl (digit T) b := by
  induction l generalizing a b with
  | nil => simp at extra
  | cons m ms ih =>
    by_cases e : m ∈ T ∧ m ∉ S
    · apply strict_tail S T ms
      simp only [digit,e.1,e.2,↓reduceIte]
      omega
    have h := sub m (by simp)
    apply ih
    · unfold digit
      split_ifs with p q <;> first | omega | exact (q (h p)).elim
    · exact fun x hx => sub x (by simp [hx])
    obtain ⟨x,hx,hg⟩ := extra
    exact ⟨x,(List.mem_cons.mp hx).resolve_left (fun eq => e (eq ▸ hg)),hg⟩

theorem Canonical.cannot {S : Fam} {pre tail : List Mask} (h : Canonical S (pre ++ tail))
    (p : Label) (fixed : ∀ x ∈ pre, x ∈ S → rename p x = x)
    (m : Mask) (hm : m ∈ S) (new : rename p m ∈ pre) (ne : m ∉ pre) : False := by
  have more : grade S pre < grade (S.image (rename p)) pre := by
    apply strict_pre S _ pre le_rfl
    · exact fun x hx hs => Finset.mem_image.mpr ⟨x,hs,fixed x hx hs⟩
    · refine ⟨_,new,Finset.mem_image_of_mem _ hm, fun q => ?_⟩
      have eq := rename_inj p (fixed _ new q)
      exact ne (eq ▸ new)
  have g := h p
  unfold grade at g
  rw [List.foldl_append,List.foldl_append] at g
  exact (not_lt_of_ge g) (strict_tail S _ tail more)

theorem canonical_suffices (l : List Mask)
    (h : ∀ S : Fam, S.card ≤ 7 → Canonical S l → Real (· ∈ S)) :
    ∀ S : Fam, S.card ≤ 7 → Real (· ∈ S) := by
  classical
  intro S hS
  by_contra n
  let bad := Finset.univ.filter (fun T : Fam => T.card ≤ 7 ∧ ¬ Real (· ∈ T))
  have mem : ∀ T, T ∈ bad ↔ T.card ≤ 7 ∧ ¬ Real (· ∈ T) := by
    intro T; simp [bad]
  obtain ⟨T,hT,top⟩ := Finset.exists_max_image bad (fun U => grade U l)
    ⟨S,(mem S).mpr ⟨hS,n⟩⟩
  obtain ⟨size,fail⟩ := (mem T).mp hT
  apply fail (h T size ?_)
  intro p
  apply top
  exact (mem _).mpr ⟨le_trans Finset.card_image_le size,
    fun e => fail (e.relabel p (fun m hm => Finset.mem_image_of_mem _ hm))⟩

#print axioms canonical_suffices
end Words6
