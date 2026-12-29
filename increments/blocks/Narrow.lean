import UnitRepair
import Three

/-!
Three levels against an arbitrary gapless column, with monotone background.
Liuning Peng, with OpenAI Codex. Uses the joining and background lemmas from
the unit repair reduction and the two-column formulation of @dataventurex.
-/
open Finset BlockRepair
namespace ThreeLevels

lemma middle {a b : ℕ} (y : ℕ → ℕ) (ab : a < b)
    (hy : (∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j)) (pos : y a < y (b-1)) :
    0 < freq (Ico a b) (fun i => y i - y a) 1 := by
  let s := (Ico a b).filter fun i => y a < y i
  have ne : s.Nonempty := ⟨b-1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,pos⟩⟩
  let i := s.min' ne
  obtain ⟨hi,yi⟩ := mem_filter.mp (show i ∈ s from min'_mem s ne)
  have ⟨ai,ib⟩ := mem_Ico.mp hi
  have lt : a < i := lt_of_le_of_ne ai (fun h => (ne_of_lt yi) (congrArg y h))
  have low : y (i-1) ≤ y a := by
    by_contra! bad
    have : i ≤ i-1 := min'_le s _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,bad⟩)
    omega
  have := hy (i-1) i (by omega) (by omega) ib
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by change y i - y a = 1; omega⟩⟩

set_option maxHeartbeats 1600000 in
theorem strict_three {a b t : ℕ} {x y u : ℕ → ℕ}
    (ab : a+1 < b) (hx : (∀ i j, a ≤ i → i ≤ j → j < b → x i ≤ x j ∧ x j + i ≤ x i + j))
    (hy : (∀ i j, a ≤ i → i ≤ j → j < b → y i ≤ y j ∧ y j + i ≤ y i + j))
    (hu : (∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j))
    (ny : y (b-1) ≤ y a + 2) (nu : u (b-1) ≤ u a + 1)
    (tot : (∑ i ∈ Ico a b, (x i + y i + u i)) = ∑ i ∈ Ico a b, (t+i))
    (strict : ∀ k, a < k → k < b →
      (∑ i ∈ Ico a k, (x i + y i + u i)) < ∑ i ∈ Ico a k, (t+i)) :
    ∃ p q : Equiv.Perm ℕ, (∀ i, i < a ∨ b ≤ i → p i = i ∧ q i = i) ∧
      ∀ i, a ≤ i → i < b → x (p i) + y (q i) + u i = t+i := by
  obtain ⟨lo,hi⟩ := ends ab tot strict
  have xt := hx a (b-1) le_rfl (by omega) (by omega)
  have pos : y a < y (b-1) := by omega
  let d := fun i => t+i - (x i + y a + u i)
  let Y := fun i => y i - y a
  let S := Ico a b
  have pair (i) (ai : a ≤ i) (ib : i < b) : x i + (d i + y a) + u i = t+i := by
    have ux := hu i (b-1) ai (by omega) (by omega)
    have xi := hx a i le_rfl ai ib
    dsimp [d]; omega
  have shift (i) (ai : a ≤ i) (ib : i < b) :
      u a + 1 ≤ d i + u i ∧ d i + u i ≤ u (b-1) + 1 := by
    have h := pair i ai ib
    have xi := hx a i le_rfl ai ib
    have xj := hx i (b-1) ai (by omega) (by omega)
    omega
  have small (i) (hi : i ∈ S) : d i ≤ 2 := by
    have ⟨ai,ib⟩ := mem_Ico.mp hi
    have := shift i ai ib
    have := hu a i le_rfl ai ib
    omega
  have smY (i) (hi : i ∈ S) : Y i ≤ 2 := by
    have ⟨ai,ib⟩ := mem_Ico.mp hi
    have := hy i (b-1) ai (by omega) (by omega)
    dsimp [Y]; omega
  have sep (i) (his : i ∈ S) (j) (hjs : j ∈ S) (di : d i = 2) : d j ≠ 0 := by
    have ⟨ai,ib⟩ := mem_Ico.mp his
    have ⟨aj,jb⟩ := mem_Ico.mp hjs
    have h := pair i ai ib
    have h' := pair j aj jb
    rcases le_total i j with ij|ji
    · have := hx i j ai ij jb
      have := hu a i le_rfl ai ib
      have := hu j (b-1) aj (by omega) (by omega)
      omega
    · have := hu j i aj ji ib
      have := shift j aj jb
      have := shift i ai ib
      omega
  have mono (i j) (ai : a ≤ i) (ij : i ≤ j) (jb : j < b) : d i + u i ≤ d j + u j := by
    have hi := pair i ai (by omega)
    have hj := pair j (by omega) jb
    have := hx i j ai ij jb
    omega
  have ye (i) (hi : i ∈ S) : Y i + y a = y i :=
    Nat.sub_add_cancel (hy a i le_rfl (mem_Ico.mp hi).1 (mem_Ico.mp hi).2).1
  have same : (∑ i ∈ S, d i) = ∑ i ∈ S, Y i := by
    have h : (∑ i ∈ S, (x i + (d i + y a) + u i)) =
        ∑ i ∈ S, (x i + (Y i + y a) + u i) := by
      refine (sum_congr rfl (fun i hi => pair i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)).trans
        (tot.symm.trans ?_)
      exact sum_congr rfl (fun i hi => by rw [ye i hi])
    simp only [sum_add_distrib] at h
    omega
  obtain ⟨r,tw,slots⟩ := balance d Y small smY (middle y (by omega) hy pos) sep same
  obtain ⟨T,ct,dis,good⟩ := pairs d u hu mono nu slots
  have step (i) (hi : i ∈ T) : x (i+1) = x i + 1 := by
    obtain ⟨ai,ib,di,dj,ui⟩ := good i hi
    have hi := pair i ai (by omega)
    have hj := pair (i+1) (by omega) ib
    omega
  obtain ⟨p,f,off,smf,ef,ff⟩ := flip T d x u dis good step small
  have fm : (∑ i ∈ S, f i) = ∑ i ∈ S, Y i := by
    have h : (∑ i ∈ S, (x (p i) + f i)) = ∑ i ∈ S, (x i + d i) :=
      sum_congr rfl ef
    have pre : (∑ i ∈ S, x (p i)) = ∑ i ∈ S, x i :=
      preserve (a:=a) (b:=b) p x (fun i hi => off i (by simp; omega))
    rw [sum_add_distrib,sum_add_distrib,pre,same] at h
    exact Nat.add_left_cancel h
  rw [ct] at ff
  obtain ⟨q,fixq,eq⟩ := recover f Y smf smY fm (ff.trans tw)
  have out (i) (hi : i < a ∨ b ≤ i) : p i = i ∧ q i = i :=
    ⟨off i (by simp; omega),fixq i (by simp; omega)⟩
  refine ⟨p,q,out,?_⟩
  intro i ai ib
  have is' : i ∈ S := mem_Ico.mpr ⟨ai,ib⟩
  have qi : q i ∈ S := mem_Ico.mpr (stays (p:=q) (fun j hj => (out j hj).2) ai ib)
  have h1 := pair i ai ib
  have h2 := ef i is'
  have h3 := ye (q i) qi
  have h4 := eq i is'
  omega

end ThreeLevels
