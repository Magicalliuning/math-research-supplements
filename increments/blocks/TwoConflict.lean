import TwoSwitch
/-!
Two simultaneous boundary exchanges. Liuning Peng with OpenAI Codex.
-/
namespace Hole.Two
open Finset
variable {m N r t l : ℕ} {s X Y U V : Bag} {B C : Fin m → Bag} {i j p q : Fin m}

lemma Swap.still (sw : Swap B l t p q U V) (ep : C p = B p) (eq : C q = B q) :
    Swap C l t p q U V := by
  exact ⟨sw.pos,by rw [ep];exact sw.lo,by rw [eq];exact sw.hi,
    ep.trans sw.left,eq.trans sw.right⟩

lemma different (h : State s l B) (d : Domain s N r t)
    (x : Swap B l r i j X Y) (y : Swap B l t p q U V)
    {a b : ℕ} (_ha : a ∈ X) (hb : b ∈ Y) (ha' : r < a ∧ a < t) (hb' : t < b)
    {w z : ℕ} (hw : w ∈ U) (hz : z ∈ V) :
    t < w ∧ r < z ∧ z < t := by
  rcases y.opposite h d hw hz with ⟨rw,wt,tz⟩|ok
  · have different : j ≠ q := by
      intro eq
      have rj : r+1 ∈ B q := by rw [← eq,x.right]; simp [token]
      rw [y.right,Multiset.mem_add] at rj
      rcases rj with rj|rj
      · have := d.sep
        simp [token] at rj
        omega
      have := y.opposite h d hw rj
      omega
    have iq : i ≠ q := by
      intro eq; have := x.lo; have := y.hi; rw [eq] at *; omega
    have pj : p ≠ j := by
      intro eq; have := y.lo; have := x.hi; rw [eq] at *; omega
    rcases lt_trichotomy b z with lt|e|gt
    · obtain ⟨C,hc,sw,rest⟩ := x.turn h
      have cq : z ∈ C q := by rw [rest q iq.symm different.symm]; exact y.high_mem hz
      have hi : l+2 ≤ (C q).sum := by rw [rest q iq.symm different.symm]; exact y.hi
      have := hc.barrier d sw.lo hi (.inr (sw.low_mem hb)) cq lt
      omega
    · subst z
      exact (different (h.unique d.nodup (x.high_mem hb) (y.high_mem hz))).elim
    · obtain ⟨C,hc,sw,rest⟩ := y.turn h
      have cj : b ∈ C j := by rw [rest j pj.symm different]; exact x.high_mem hb
      have hi : l+2 ≤ (C j).sum := by rw [rest j pj.symm different]; exact x.hi
      have := hc.barrier d sw.lo hi (.inr (sw.low_mem hz)) cj gt
      omega
  · exact ⟨ok.2.2,ok.1,ok.2.1⟩

lemma clash (h : State s l B) (d : Domain s N r t)
    (x : Swap B l r i j X Y) (y : Swap B l t p q U V)
    {a b : ℕ} (ha : a ∈ X) (hb : b ∈ Y) (ha' : r < a ∧ a < t) (hb' : t < b)
    {w z : ℕ} (hw : w ∈ U) (hz : z ∈ V) : False := by
  have ⟨tw,rz,zt⟩ := different h d x y ha hb ha' hb' hw hz
  have ip : i ≠ p := by
    intro eq
    have wi := y.low_mem hw
    rw [← eq,x.left,Multiset.mem_add] at wi
    rcases wi with e|e
    · unfold token at e; split at e <;> simp at e; omega
    · have := x.opposite h d e hb
      omega
  have jq : j ≠ q := by
    intro eq
    let L : Bag →+ ℕ := Multiset.sumAddMonoidHom.comp
      (Multiset.mapAddMonoidHom (fun v => if v < t then v else 0))
    have first : L Y = 0 := by
      change (Y.map (fun v => if v < t then v else 0)).sum = 0
      have e : Y.map (fun v => if v < t then v else 0) = Y.map (fun _ => 0) := by
        refine Multiset.map_congr rfl ?_
        intro v hv
        have := x.opposite h d ha hv
        exact if_neg (by omega)
      rw [e]; simp [Multiset.sum_replicate]
    have second : L V = V.sum := by
      change (V.map (fun v => if v < t then v else 0)).sum = _
      have e : V.map (fun v => if v < t then v else 0) = V.map id := by
        refine Multiset.map_congr rfl ?_
        intro v hv
        have := y.opposite h d hw hv
        exact if_pos (by omega)
      rw [e,Multiset.map_id]
    have e := congrArg L (x.right.symm.trans ((congrArg B eq).trans y.right))
    have tt : L (token (t+1)) = 0 := by
      change ((token (t+1)).map (fun v => if v < t then v else 0)).sum = _
      simp [token]
    have rr : L (token (r+1)) = r+1 := by
      change ((token (r+1)).map (fun v => if v < t then v else 0)).sum = _
      simp [token,d.sep]
    rw [map_add,map_add,first,second,tt,rr] at e
    obtain ⟨W,ew⟩ := Multiset.exists_cons_of_mem hw
    have uv := (y.balance h).1
    rw [ew,Multiset.sum_cons] at uv
    omega
  have iq : i ≠ q := by
    intro eq
    have hh := x.lo; rw [eq] at hh
    have := y.hi
    omega
  have jp : j ≠ p := by
    intro eq
    have hh := x.hi; rw [eq] at hh
    have := y.lo
    omega
  have za : z < a := by
    rcases lt_trichotomy z a with lt|e|gt
    · exact lt
    · subst z; exact (iq (h.unique d.nodup (x.low_mem ha) (y.high_mem hz))).elim
    · have := h.barrier d x.lo y.hi (.inr (x.low_mem ha)) (y.high_mem hz) gt
      omega
  obtain ⟨C,hc,sc,rest⟩ := x.turn h
  have sy := y.still (rest p ip.symm jp.symm) (rest q iq.symm jq.symm)
  obtain ⟨D,hd,sd,same⟩ := sy.turn hc
  have ai : a ∈ D i := by rw [same i ip iq]; exact sc.high_mem ha
  have hi : l+2 ≤ (D i).sum := by rw [same i ip iq]; exact sc.hi
  have := hd.barrier d sd.lo hi (.inr (sd.low_mem hz)) ai za
  omega

lemma impossible (h : State s l B) (d : Domain s N r t)
    (x : Swap B l r i j X Y)
    {a b : ℕ} (ha : a ∈ X) (hb : b ∈ Y) (ha' : r < a ∧ a < t) (hb' : t < b) : False := by
  have d1 := d.pos
  have d2 := d.sep
  have d3 := d.top
  have d4 := (d.mem _).mp (h.mem (x.high_mem hb))
  obtain ⟨p,q,U,V,y⟩ := build (a:=t) d h x.lo x.hi (by omega) (by omega)
    (by omega) (by omega) (.inr (x.low_mem ha)) (x.high_mem hb) ha'.2 hb' (by omega)
  obtain ⟨S,e⟩ := Multiset.exists_cons_of_mem hb
  have ex := x.balance h
  rw [e,Multiset.sum_cons] at ex
  have ey := y.balance h
  obtain ⟨w,hw,_⟩ := entry U (by omega)
  obtain ⟨z,hz,_⟩ := entry V (by omega)
  exact clash h d x y ha hb ha' hb' hw hz
end Hole.Two
