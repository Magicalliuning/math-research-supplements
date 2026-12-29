import Directed

/-! If a simultaneous terminal exchange reaches the half threshold from
very close below, both directed terms are individually large. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Switch
open SimpleGraph
open scoped Classical
variable {n : ℕ} {a b : Fin n} {H : SimpleGraph (Fin n)} {X Z : Set (Fin n)}

theorem conflict_iff (hab : a ≠ b) (hd : Compressed a b H) (hz : Clean a b Z)
    (ht : touches H a b) :
    (cuts a b H X \ cuts a b H Z).Nonempty ↔ Conflict a b H X Z := by
  refine ⟨conflict_of_state hd,?_⟩
  rintro ⟨i,j,hi,hj,hr,hx,he⟩
  let G := move a b Z H
  have htg : touches G a b := touch_back hz (by unfold G;rw [invol hz];exact ht)
  have hr' : (inside a b G).Reachable i j := by unfold G;rw [inside_move];exact hr
  have hne : (cuts a b G X).Nonempty := by
    apply (cut_nonempty_iff hab htg).mpr
    by_cases h : i ∈ Z
    · right
      have turn {v} (hv : PrivateAt a b H v) (hm : v ∈ Z) : PrivateAt b a G v :=
        ⟨hv.2.1.ne.symm,(moved_b hz hm).mpr hv.2.1,fun e => hv.2.2 ((moved_a hz hm).mp e)⟩
      exact ⟨i,j,turn hi h,turn hj (he.mp h),by rw [swap_inside a b];exact hr',hx⟩
    · left
      have stay {v} (hv : PrivateAt a b H v) (hm : v ∉ Z) : PrivateAt a b G v :=
        ⟨hv.1,(same_a hz hm).mpr hv.2.1,fun e => hv.2.2 ((same_b hz hm).mp e)⟩
      exact ⟨i,j,stay hi h,stay hj (mt he.mpr h),hr',hx⟩
  apply (Set.ncard_pos (Set.toFinite _)).mp
  rw [← directed_identity hab hd hz X]
  exact (Set.ncard_pos (Set.toFinite _)).mpr hne

theorem directed_floor (hab : a ≠ b) (hd : Compressed a b H) (hz : Clean a b Z)
    (hw : (cuts a b H X \ cuts a b H Z).Nonempty) :
    (wired H a b).ncard ≤ (cuts a b H X \ cuts a b H Z).ncard * 2^(2*n) := by
  rw [← directed_identity hab hd hz X, ← (same_totals hz H).2]
  apply arbitrary_floor hab
  apply (Set.ncard_pos (Set.toFinite _)).mp
  rw [directed_identity hab hd hz X]
  exact (Set.ncard_pos (Set.toFinite _)).mpr hw

theorem threshold_iff (hab : a ≠ b) (hx : Clean a b X) (H : SimpleGraph (Fin n)) :
    IsHalfConnected (move a b X H) ↔
      2*(connectingCount H + (cuts a b H X).ncard) =
        2^H.edgeSet.ncard + 2*(cuts a b (move a b X H) X).ncard := by
  unfold IsHalfConnected
  rw [(same_totals hx H).1,← exchange_identity hab hx H,mul_add]
  omega

theorem small_exchange (hab : a ≠ b) (hx : Clean a b X)
    (hpos : connectingCount H < connectingCount (move a b X H))
    (hclose : (connectingCount (move a b X H) - connectingCount H) * 2^(2*n)
       < (wired H a b).ncard) :
    (wired H a b).ncard ≤ (cuts a b H X).ncard * 2^(2*n) ∧
    (wired H a b).ncard ≤ (cuts a b (move a b X H) X).ncard * 2^(2*n) := by
  have he := exchange_identity hab hx H
  have hg : 0 < (cuts a b H X).ncard := by omega
  have hf := arbitrary_floor hab ((Set.ncard_pos (Set.toFinite _)).mp hg)
  refine ⟨hf,?_⟩
  have hb : 0 < (cuts a b (move a b X H) X).ncard := by
    by_contra! h
    have ha : connectingCount (move a b X H) - connectingCount H =
        (cuts a b H X).ncard := by omega
    rw [ha] at hclose
    exact (not_lt_of_ge hf) hclose
  have hd := arbitrary_floor hab ((Set.ncard_pos (Set.toFinite _)).mp hb)
  rwa [(same_totals hx H).2] at hd

theorem half_cancellation (hab : a ≠ b) (hx : Clean a b X)
    (hh : IsHalfConnected (move a b X H))
    (hpos : 2 * connectingCount H < 2^H.edgeSet.ncard)
    (hclose : (2^H.edgeSet.ncard - 2*connectingCount H) * 2^(2*n)
      < 2^H.edgeSet.ncard) :
    2^H.edgeSet.ncard ≤ (cuts a b H X).ncard * 2^(2*n+1) ∧
    2^H.edgeSet.ncard ≤ (cuts a b (move a b X H) X).ncard * 2^(2*n+1) := by
  have hp := split_plus_connected (move a b X H) a b
  rw [(same_totals hx H).2] at hp
  unfold IsHalfConnected at hh
  rw [(same_totals hx H).1] at hh
  have he : 2^H.edgeSet.ncard - 2*connectingCount H =
      2*(connectingCount (move a b X H) - connectingCount H) := by omega
  rw [he,mul_assoc] at hclose
  obtain ⟨h,k⟩ := small_exchange (H:=H) hab hx (by omega) (by omega)
  rw [pow_succ 2 (2*n),← mul_assoc,← mul_assoc]
  omega

#print axioms conflict_iff
#print axioms directed_floor
#print axioms threshold_iff
#print axioms small_exchange
#print axioms half_cancellation
end OMA.S_half_connected_spanning_subgraphs.Join.Switch
