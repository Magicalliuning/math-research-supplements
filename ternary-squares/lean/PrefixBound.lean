import PrefixMass

namespace HalfRuns
namespace Cross

/-- Any earlier collection is allowed. Its total length is bounded
by the excess above twice the penultimate length. -/
theorem sum_rule {X t u v : ℕ} (ts : List ℕ) (hx : X%27=9)
    (hm : MirrorDigits (3*v+1) X) (hu : t<u) (hv : u<v)
    (hh : Hit X u) (hi : Hit X v) (ho : (t::ts).Pairwise (· > ·))
    (hl : ∀ i∈t::ts, Hit X i) :
    2*u+t+ts.sum≤v ∧ (u<2*t ∨ 2*u+t+2≤v) := by
  obtain ⟨ht,s,hs⟩ := hl t (by simp)
  obtain ⟨hu',r,hw⟩ := hh
  obtain ⟨hv',p,hp⟩ := hi
  have hm' : MirrorDigits (3*u+1) X := fun i hi => hm i (by omega)
  obtain ⟨b,_,g⟩ := law hu' hx hm' hw
  obtain ⟨c,hc,f⟩ := law hv' hx hm hp
  have hh := Inverse.after_two ht hu hv hx hm hs hw hp
  let d := v-2*u
  have hd : v=2*u+d := by unfold d;omega
  have hf := front_of_two hd g f
  have hz : u<2*t ∨ t+2≤d := by
    have he := strict_gap ht hu hx hm' hs hw
    by_cases ha : u<2*t
    · exact Or.inl ha
    obtain ⟨a,_,h⟩ := law ht hx (fun i hi => hm i (by omega)) hs
    exact Or.inr (far ht (by omega) (by omega) h hf)
  have hd' : 2≤d := by
    have he := three_scale ht hu hv hx hm hs hw hp
    omega
  have h1 : ∀ i∈t::ts, i<u ∧ Hit X i := by
    intro i h
    refine ⟨?_,hl i h⟩
    rcases List.mem_cons.mp h with h|h
    · omega
    · exact lt_trans ((List.pairwise_cons.mp ho).1 i h) hu
  have hg := front_sum _ hx hm' hw g hf hd' hc ho h1
  rw [List.sum_cons] at hg
  omega

theorem all_three {X t u v : ℕ} (hx : X%27=9) (hm : MirrorDigits (3*v+1) X)
    (hu : t<u) (hv : u<v) (ht : Hit X t) (hh : Hit X u) (hi : Hit X v) :
    2*u+t≤v ∧ (u<2*t ∨ 2*u+t+2≤v) := by
  have h := sum_rule [] hx hm hu hv hh hi (by simp) (by simpa using ht)
  simpa using h

theorem sum_first {L x y t u v : ℕ} (ts : List ℕ) (hw : SFAWindow L x y)
    (hx : 3 ∣ x) (hn : ¬9 ∣ x) (he : 3*v+1≤L) (hu : t<u) (hv : u<v)
    (hh : Hit (x^2) u) (hi : Hit (x^2) v) (ho : (t::ts).Pairwise (· > ·))
    (hl : ∀ i∈t::ts, Hit (x^2) i)
    (hf : v<2*u+t+ts.sum ∨ (2*t≤u ∧ v<2*u+t+2)) :
    SFAFirst L (x^2) ∧ ¬MirrorDigits (3*v+1) (x^2) := by
  have hb : ¬MirrorDigits (3*v+1) (x^2) := by
    intro hm
    have h := sum_rule ts (Grow.short_tail_square hx hn) hm hu hv hh hi ho hl
    omega
  exact ⟨window_first hw (fun hm => hb (fun i hi => hm i (by omega))),hb⟩

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.sum_rule
#print axioms HalfRuns.Cross.all_three
#print axioms HalfRuns.Cross.sum_first
