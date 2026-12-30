import PrefixBound

namespace HalfRuns
namespace Cross

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas n+lucas (n+1)

theorem second_min {t u X : ℕ} (hx : X%27=9) (hm : MirrorDigits (3*u+1) X)
    (hu : t<u) (ht : Hit X t) (hh : Hit X u) : 7≤u := by
  obtain ⟨h,s,hs⟩ := ht
  obtain ⟨_,r,hw⟩ := hh
  have hg := strict_gap h hu hx hm hs hw
  by_contra! hn
  have he : t=3 ∧ u=5 := by omega
  obtain ⟨rfl,rfl⟩ := he
  exact Inverse.exceptional (Or.inl ⟨X,s,r,hx,hm,hs,hw⟩)

theorem lucas_step {n a b c : ℕ} (ha : lucas n≤a) (hb : lucas (n+1)≤b) (hc : a+b≤c) :
    lucas (n+2)≤c ∧ lucas (n+2+1)≤c+b := by
  have h1 : lucas (n+2)≤c := by rw [lucas];omega
  have h2 : lucas (n+2+1)=lucas (n+1)+lucas (n+2) := by
    change lucas ((n+1)+2)=_
    rw [lucas]
  omega

/-- A chain of n≥3 lengths has last length at least the Lucas number
L_(2n) and sum at least L_(2n+1). The order in the list is decreasing. -/
theorem heights {v u t X : ℕ} (ts : List ℕ) (hx : X%27=9)
    (hm : MirrorDigits (3*v+1) X) (hu : t<u) (hv : u<v)
    (hh : Hit X u) (hi : Hit X v) (ho : (t::ts).Pairwise (· > ·))
    (hl : ∀ i∈t::ts, Hit X i) :
    lucas (2*(ts.length+3))≤v ∧ lucas (2*(ts.length+3)+1)≤v+u+t+ts.sum := by
  induction ts generalizing t u v with
  | nil =>
    have ht := hl t (by simp)
    have he := second_min hx (fun i hi => hm i (by omega)) hu ht hh
    have hg := all_three hx hm hu hv ht hh hi
    have h3 := ht.1
    change 18≤v ∧ 29≤v+u+t+0
    omega
  | cons j js ih =>
    have he := sum_rule (j::js) hx hm hu hv hh hi ho hl
    rw [List.sum_cons] at he
    have ht := hl t (by simp)
    obtain ⟨hj,ho'⟩ := List.pairwise_cons.mp ho
    have h0 : j<t := hj j (by simp)
    have hl' : ∀ i∈j::js, Hit X i := fun i h => hl i (by simp [h])
    have h := ih (fun i hi => hm i (by omega)) h0 hu ht hh ho' hl'
    have hv' := lucas_step h.1 h.2 (by omega : u+(u+t+j+js.sum)≤v)
    rw [List.length_cons,List.sum_cons,show 2*(js.length+1+3)=2*(js.length+3)+2 by omega]
    exact ⟨hv'.1,by omega⟩

theorem height_first {L x y t u v : ℕ} (ts : List ℕ) (hw : SFAWindow L x y)
    (hx : 3 ∣ x) (hn : ¬9 ∣ x) (he : 3*v+1≤L) (hu : t<u) (hv : u<v)
    (hh : Hit (x^2) u) (hi : Hit (x^2) v) (ho : (t::ts).Pairwise (· > ·))
    (hl : ∀ i∈t::ts, Hit (x^2) i) (hf : L≤3*lucas (2*(ts.length+3))) :
    SFAFirst L (x^2) ∧ ¬MirrorDigits (3*v+1) (x^2) := by
  have hb : ¬MirrorDigits (3*v+1) (x^2) := by
    intro hm
    have h := heights ts (Grow.short_tail_square hx hn) hm hu hv hh hi ho hl
    omega
  exact ⟨window_first hw (fun hm => hb (fun i hi => hm i (by omega))),hb⟩

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.second_min
#print axioms HalfRuns.Cross.lucas_step
#print axioms HalfRuns.Cross.heights
#print axioms HalfRuns.Cross.height_first
