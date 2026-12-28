import Batch
import Samples
namespace Checkpoint
open Mesh Remainder
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def plan : ℕ → Plan
  | 0 => ⟨36,32,-1250,900,1600,2650⟩
  | 1 => ⟨36,32,-990,780,1650,2650⟩
  | 2 => ⟨46,32,-750,690,1700,2750⟩
  | 3 => ⟨46,32,-590,630,1700,2800⟩
  | 4 => ⟨54,40,-425,580,1600,2800⟩
  | 5 => ⟨50,40,-250,540,1600,2800⟩
  | _ => ⟨46,32,-80,520,1600,2800⟩

def selected (k : ℕ) (s e : Bool) :=
  4*k + 2*s.toNat + e.toNat

def matchesCase (k : ℕ) (s e : Bool) (x : Sample) : Bool :=
  let g := plan k
  let p := g.test s e
  decide (x.k=k ∧ x.n=2*g.half ∧ x.R=g.R ∧ x.slope=g.slope ∧
    x.beta=p.beta ∧ x.eta=p.eta ∧ x.b=x.n ∧ x.a=x.n-x.n/(13-k) ∧
    x.j=x.R*3/4 ∧ x.a ≤ x.b ∧ x.b ≤ x.a+g.half ∧ x.j < x.R ∧
    x.a < top g.half (12-k) ∧ x.b < top g.half (13-k) ∧
    x.d.m ≤ 14*8192)

def complete : Bool :=
  (List.range 7).all fun k => [false,true].all fun s => [false,true].all fun e =>
    match entries[selected k s e]? with
    | none => false
    | some x => matchesCase k s e x

theorem headers : complete = true := by decide +kernel
theorem counts : entries.length = 28 ∧
    (entries.map (fun x => 8*(x.R+1))).sum = 7904 := by decide +kernel

theorem samplesPass : entries.all Sample.ok = true := by
  simp only [entries,List.all_cons,audit0,audit1,audit2,audit3,audit4,audit5,audit6,audit7,audit8,audit9,audit10,audit11,audit12,audit13,audit14,audit15,audit16,audit17,audit18,audit19,audit20,audit21,audit22,audit23,audit24,audit25,audit26,audit27,List.all_nil,Bool.and_self]

theorem member {k : ℕ} (hk : 2*k ≤ 13) (s e : Bool) :
    ∃ x : Sample, entries[selected k s e]? = some x ∧
      matchesCase k s e x = true ∧ x.ok=true := by
  have a := headers
  simp only [complete,List.all_eq_true] at a
  have mem (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have z := a k (List.mem_range.mpr (by omega)) s (mem s) e (mem e)
  cases h : entries[selected k s e]? with
  | none => rw [h] at z; contradiction
  | some x =>
    rw [h] at z
    exact ⟨x,rfl,z,List.all_eq_true.mp samplesPass x (List.mem_of_getElem? h)⟩

/-- Each of the 28 parameter choices has one certified complete box.
The edges, targets (reward removed) and old rows are in Samples.
The derivative and node enclosures are explicit remaining hypotheses. -/
theorem samplesContinuous {k : ℕ} (hk : 2*k ≤ 13) (s e : Bool) :
    ∃ x : Sample, entries[selected k s e]? = some x ∧ matchesCase k s e x = true ∧
      ∀ (u v : ℝ), u ∈ U → v ∈ U → ∀ a b : Cell x.R, b.i=x.j →
        ∀ p : Pay, Envelope u v p x.E x.d.fan →
          0 ≤ p.slack a.val b.val →
          budget u a x.V + p.charge a.val b.val ≤ both v b.w (fun i j => (x.T i j:ℝ)) := by
  obtain ⟨x,ix,hx,pass⟩ := member hk s e
  refine ⟨x,ix,hx,?_⟩
  intro u v hu hv a b h p env sl
  exact transfer (d:=x.d) hu hv a b env (by rw [h]; exact pass) sl

/-- The actual full-table proof obligation is not discharged by the
checkpoint. Its finite predicate is independent of any continuous input. -/
theorem original {D : Bank} (pass : full 13 plan D = true)
    {k : ℕ} (hk : 2*k ≤ 13) {X T Z q : ℝ}
    (p : Profiles 13 plan D k X T Z) (hx : 1/3 ≤ X)
    (support : 0 ≤ 4*X-3*q) (hT : 0 < T) (area : 3*T*q=3*T*X-Z) : False :=
  impossible pass hk p hx support hT area

end Checkpoint
