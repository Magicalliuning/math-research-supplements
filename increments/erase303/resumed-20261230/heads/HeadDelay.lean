import Near

/-!
# One common cut parity at each width

Liuning Peng (@Magicalliuning), with OpenAI Codex.
Based on the projected starts of Growth and Near, and on @Ho2ru's
cut-window language in Left to Solve notes 2662963 and 2663208.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
namespace Heads
noncomputable section

def Late (p r s : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ B : ℕ, ∃ k ≥ B, cut k % 2 = p ∧
    ∀ j < r, D (headAt k+s+j) = f j

def radius (r : ℕ) := 10*(r+r)^2+r

/-- All r-words, including those with initial zeros. The delay and
the unbounded set of cuts may vary with the word. The phase cannot. -/
def Sweep (p r : ℕ) : Prop :=
  ∀ f : ℕ → ℕ, (∀ j, f j < 10) →
    ∃ s, 2 ≤ s ∧ s ≤ radius r ∧ Late p r s f

theorem fixed_color {ι : Type} [Fintype ι] (P : ι → ℕ → Prop)
    (h : ∀ B : ℕ, ∃ i, ∃ k ≥ B, P i k) :
    ∃ i, ∀ B : ℕ, ∃ k ≥ B, P i k := by
  classical
  by_contra! none
  choose bound stop using none
  obtain ⟨i,k,hk,hik⟩ := h (Finset.univ.sup bound)
  exact stop i k ((Finset.le_sup (f:=bound) (Finset.mem_univ i)).trans hk) hik

theorem common_phase (r : ℕ) (hr : 0 < r) : Sweep 0 r ∨ Sweep 1 r := by
  by_contra bad
  unfold Sweep at bad
  push Not at bad
  obtain ⟨⟨u,hu,miss₀⟩,v,hv,miss₁⟩ := bad
  let f := fun j => if j < r then u j else v (j-r)
  let M := 10*(r+r)^2
  let P := fun (i : Fin 2 × Fin (M+1)) (k : ℕ) =>
    cut k % 2 = i.1.val ∧ 2 ≤ i.2.val ∧
    ∀ j < r+r, D (headAt k+i.2.val+j) = f j
  have often (B : ℕ) : ∃ i, ∃ k ≥ B, P i k := by
    obtain ⟨k,hk,s,lo,hi,e⟩ := near (r+r) (by omega) f
      (by intro j;unfold f;split;exact hu _;exact hv _) B
    exact ⟨(⟨cut k%2,Nat.mod_lt _ (by decide)⟩,⟨s,Nat.lt_succ_of_le hi⟩),k,hk,rfl,lo,e⟩
  obtain ⟨⟨p,s⟩,rep⟩ := fixed_color P often
  obtain ⟨_,_,_,lo,_⟩ := rep 0
  change 2 ≤ s.val at lo
  have hi : s.val ≤ 10*(r+r)^2 := Nat.le_of_lt_succ s.isLt
  by_cases hp : p.val = 0
  · apply miss₀ s.val lo (by unfold radius;omega)
    intro B
    obtain ⟨k,hk,e,_,eq⟩ := rep B
    refine ⟨k,hk,e.trans hp,?_⟩
    intro j hj
    exact (eq j (by omega)).trans (if_pos hj)
  · have hp' : p.val = 1 := by omega
    apply miss₁ (s.val+r) (by omega) (by unfold radius;omega)
    intro B
    obtain ⟨k,hk,e,_,eq⟩ := rep B
    refine ⟨k,hk,e.trans hp',?_⟩
    intro j hj
    rw [←Nat.add_assoc, Nat.add_assoc (headAt k+s.val)]
    have z := eq (r+j) (by omega)
    simpa [f] using z

/-- Exact correspondence between the half-cut coordinates and the
start-parity language of the original local eligibility criterion. -/
theorem rich_iff (p : ℕ) (hp : p < 2) :
    Rich p ↔ ∀ r f, Supports p f → Late p r 0 f := by
  constructor
  · intro rich r f hf B
    let u := fun j => f (j/2)
    have hu : Supports p u := ⟨fun _ => hf.1 _,hf.2⟩
    obtain ⟨k,hk,phase,showing⟩ := rich u hu (2*r+2) (B+2*r+3)
    change cut k%2 = p at phase
    have ahead : k ≤ cut k := longer_tape _
    refine ⟨k,by omega,phase,?_⟩
    intro j hj
    have e := showing (2*j+p) (by omega) (by omega)
    have pos : ((stream k).length+(2*j+p))/2 = headAt k+0+j := by
      change (cut k+(2*j+p))/2=_
      unfold headAt
      omega
    rw [pos,stable (by unfold headAt;omega)] at e
    exact e.trans (congrArg f (show (2*j+p)/2=j by omega))
  · intro all u hu r B
    let f := fun j => u (2*j+p)
    have hf : Supports p f := by
      refine ⟨fun _ => hu.1 _,?_⟩
      intro h
      simpa [f,h] using hu.2 h
    obtain ⟨k,hk,phase,showing⟩ := all r f hf (B+2*r+3)
    have ahead : k ≤ cut k := longer_tape _
    refine ⟨k,by omega,phase,?_⟩
    intro j hj turn
    have pos : ((stream k).length+j)/2 = headAt k+0+j/2 := by
      change (cut k+j)/2=_
      unfold headAt
      omega
    rw [pos,stable (by unfold headAt;omega)]
    exact (showing (j/2) (by omega)).trans (congrArg u (show 2*(j/2)+p=j by omega))

theorem rich_sweep {p : ℕ} (hp : p < 2) (rich : Rich p) {r : ℕ} (hr : 0 < r) :
    Sweep p r := by
  intro f hf
  let v := fun j => if j < 2 then 1 else f (j-2)
  have hv : Supports p v := by
    constructor
    · intro j
      unfold v
      split
      · decide
      · exact hf _
    · simp [v]
  refine ⟨2,le_rfl,by unfold radius;nlinarith,?_⟩
  intro B
  obtain ⟨k,hk,phase,win⟩ := (rich_iff _ hp).mp rich (r+2) v hv B
  refine ⟨k,hk,phase,?_⟩
  intro j hj
  have e := win (2+j) (by omega)
  simpa only [v,Nat.add_zero,if_neg (show ¬ 2+j < 2 by omega),Nat.add_sub_cancel_left,Nat.add_assoc] using e

def Ends (f z : ℕ → ℕ) (r h : ℕ) := ∀ j < h, f (r+j) = z j

/-- A delay can decrease by any positive amount. Only windows in a
single chosen terminal cylinder must recur with a smaller delay. -/
def Closure (p r h : ℕ) (z : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℕ, Supports p f → Ends f z r h →
    ∀ s : ℕ, 0 < s → s ≤ radius (r+h) → Late p (r+h) s f →
      ∃ b < s, Late p (r+h) b f

theorem recover {p r h : ℕ} {z : ℕ → ℕ}
    (sweep : Sweep p (r+h)) (hz : ∀ j, z j < 10) (step : Closure p r h z)
    (hr : 0 < r) (f : ℕ → ℕ) (hf : Supports p f) : Late p r 0 f := by
  classical
  let g := fun i => if i < r then f i else z (i-r)
  have hg : Supports p g := by
    constructor
    · intro j
      unfold g
      split
      · exact hf.1 _
      · exact hz _
    · simpa [g,hr] using hf.2
  have tail : Ends g z r h := by
    intro j _
    simp [g]
  obtain ⟨s,_,le,hit⟩ := sweep g hg.1
  have ex : ∃ b, Late p (r+h) b g := ⟨s,hit⟩
  have e := Nat.find_spec ex
  have zero : Nat.find ex = 0 := by
    by_contra! n
    obtain ⟨b,lt,hb⟩ := step g hg tail _ (Nat.pos_of_ne_zero n)
      ((Nat.find_min' ex hit).trans le) e
    exact Nat.find_min ex lt hb
  rw [zero] at e
  intro B
  obtain ⟨k,hk,phase,ok⟩ := e B
  exact ⟨k,hk,phase,fun j hj => (ok j (by omega)).trans (if_pos hj)⟩

/-- At every width r there is a phase with bounded delays by common_phase.
The requirement below is that, possibly after adding a common terminal
test word, one of the sweeping phases can also shorten positive delays. -/
theorem delay_criterion : Target ↔
    ∀ r : ℕ, 0 < r → ∃ p h : ℕ, p < 2 ∧ Sweep p (r+h) ∧
      ∃ z : ℕ → ℕ, (∀ j, z j < 10) ∧ Closure p r h z := by
  constructor
  · intro full r hr
    obtain ⟨p,hp,rich⟩ : ∃ p < 2, Rich p := by
      rcases product_iff.mp full with a|b
      · exact ⟨0,by decide,a⟩
      · exact ⟨1,by decide,b⟩
    refine ⟨p,0,hp,rich_sweep hp rich hr,fun _ => 0,fun _ => (by decide : 0 < 10),?_⟩
    intro f hf _ s hs _ _
    exact ⟨0,hs,(rich_iff _ hp).mp rich _ f hf⟩
  · intro test
    have ex (r : ℕ) : ∃ p : Fin 2, ∀ f, Supports p.val f → Late p.val r 0 f := by
      obtain ⟨p,h,hp,sw,z,hz,ok⟩ := test (r+1) (by omega)
      refine ⟨⟨p,hp⟩,?_⟩
      intro f hf B
      obtain ⟨k,hk,phase,win⟩ := recover sw hz ok (by omega) f hf B
      exact ⟨k,hk,phase,fun j hj => win j (by omega)⟩
    obtain ⟨p,good⟩ := fixed_color
      (fun i : Fin 2 => fun r => ∀ f, Supports i.val f → Late i.val r 0 f)
      (fun B => by obtain ⟨i,e⟩ := ex B;exact ⟨i,B,le_rfl,e⟩)
    apply if_rich (p:=p.val)
    apply (rich_iff _ p.isLt).mpr
    intro r f hf B
    obtain ⟨t,ht,all⟩ := good r
    obtain ⟨k,hk,phase,win⟩ := all f hf B
    exact ⟨k,hk,phase,fun j hj => win j (by omega)⟩

end
end Heads
end Suffix303
#print axioms Suffix303.Heads.common_phase
#print axioms Suffix303.Heads.rich_iff
#print axioms Suffix303.Heads.rich_sweep
#print axioms Suffix303.Heads.recover
#print axioms Suffix303.Heads.delay_criterion
