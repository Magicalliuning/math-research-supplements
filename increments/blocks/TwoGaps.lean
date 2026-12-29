import TwoConflict
/-!
The two-hole theorem. Liuning Peng with OpenAI Codex.
-/
namespace Hole.Two
open Finset
variable {m N r t l a : ℕ} {s X Y : Bag} {B : Fin m → Bag} {i j : Fin m}

lemma singleton_cut (d : Domain s N r t) (h : State s l B) (mean : N*m ≤ s.sum)
    (lo : (B i).sum ≤ l) (le : l < N)
    (labels : ∀ k, l+2 ≤ (B k).sum → ∀ x ∈ B k, l < x) : False := by
  have bound (k : Fin m) : (B k).sum ≤ N := by
    rcases h.cut k with low|high
    · omega
    obtain ⟨v,hv,_⟩ := entry (B k) (by omega)
    have e := (d.mem _).mp (h.mem hv)
    have bd := h.bound (i:=i) (x:=0) (.inl rfl) hv e.1
    obtain ⟨R,er⟩ := Multiset.exists_cons_of_mem hv
    rw [er,Multiset.sum_cons] at bd ⊢
    by_cases pos : 0 < R.sum
    · obtain ⟨w,hw,bw⟩ := entry R pos
      have wk : w ∈ B k := by rw [er]; simp [hw]
      have := labels k high w wk
      omega
    · omega
  have low : s.sum < N*m := by
    rw [← h.cover,Multiset.sum_sum]
    calc
      _ < ∑ _k : Fin m, N := sum_lt_sum (fun k _ => bound k) ⟨i,mem_univ _,by omega⟩
      _ = _ := by simp [mul_comm]
  omega

lemma middle_low (d : Domain s N r t) (h : State s l B) (mean : N*m ≤ s.sum)
    (lo : (B i).sum ≤ l) (hi : l+2 ≤ (B j).sum) {v} (hv : v ∈ B j) :
    t < v := by
  have vr := h.high d lo hi hv
  have ev := (d.mem _).mp (h.mem hv)
  have rp := d.pos
  by_contra! small
  obtain ⟨p,q,U,V,x⟩ := build (a:=r) d h lo hi d.pos
    (by omega) (by omega) (by omega) (x:=0) (.inl rfl) hv d.pos vr (by omega)
  have bx := x.balance h
  have ne : 0 < U.sum := by
    by_contra! z
    apply singleton_cut d h mean lo (by omega)
    intro k upper w hw
    have := h.high d lo upper hw
    omega
  obtain ⟨a,ha,_⟩ := entry U ne
  obtain ⟨b,hb,_⟩ := entry V (by omega)
  rcases x.opposite h d ha hb with ⟨ra,at',tb⟩|⟨rb,bt,ta⟩
  · exact impossible h d x ha hb ⟨ra,at'⟩ tb
  · obtain ⟨C,hc,y,_⟩ := x.turn h
    exact impossible hc d y hb ha ⟨rb,bt⟩ ta

lemma no_cut (d : Domain s N r t) (h : State s l B) (mean : N*m ≤ s.sum)
    (lo : (B i).sum ≤ l) (hi : l+2 ≤ (B j).sum) : False := by
  obtain ⟨v,hv,_⟩ := entry (B j) (by omega)
  have tv := middle_low d h mean lo hi hv
  have ev := (d.mem _).mp (h.mem hv)
  have pos := d.pos
  have sep := d.sep
  obtain ⟨p,hp⟩ := h.locate ((d.mem (t-1)).mpr ⟨by omega,by omega,by omega,by omega⟩)
  have low : (B p).sum ≤ l := (h.cut p).resolve_right
    (fun hh => by have := middle_low d h mean lo hh hp; omega)
  obtain ⟨u,w,U,V,x⟩ := build (a:=t) d h low hi (by omega) (by omega)
    (by omega) (by omega) (.inr hp) hv (by omega) tv (by omega)
  have bx := x.balance h
  have ne : 0 < U.sum := by
    by_contra! z
    apply singleton_cut d h mean lo (by omega)
    intro k upper y hy
    have := middle_low d h mean lo upper hy
    omega
  obtain ⟨a,ha,_⟩ := entry U ne
  obtain ⟨b,hb,_⟩ := entry V (by omega)
  obtain ⟨C,hc,y,_⟩ := x.turn h
  have ta := middle_low d hc mean y.lo y.hi (y.high_mem ha)
  have tb := middle_low d h mean x.lo x.hi (x.high_mem hb)
  have := x.opposite h d ha hb
  omega

theorem gapless (d : Domain s N r t) (h : Optimal s B) (mean : N*m ≤ s.sum) :
    ∀ i j, (B i).sum < (B j).sum → ∃ k, (B k).sum = (B i).sum + 1 := by
  intro i j lt
  by_contra! missing
  have cut : Cut B (B i).sum := by
    intro k
    have := missing k
    omega
  exact no_cut d ⟨h,cut⟩ mean (i:=i) le_rfl (j:=j) (by have := missing j; omega)

theorem packets (d : Domain s N r t) (hm : 1 ≤ m) (mean : N*m ≤ s.sum) :
    ∃ B : Fin m → Bag, (∑ i, B i) = s ∧
      ∀ i j, (B i).sum < (B j).sum → ∃ k, (B k).sum = (B i).sum + 1 := by
  obtain ⟨B,h⟩ := minimizing hm s
  exact ⟨B,h.cover,gapless d h mean⟩
end Hole.Two
