import Closure
/-! From an entirely finite predicate to a contradiction for continuous
paths with the indicated analytic data and the actual moment identities. -/
namespace Mesh
open Remainder Shadow
noncomputable section
variable {h R k l : ℕ}

/-- Package the already proved path inequality as a single aggregate row
for the earlier Trace interface. No traversal hypothesis enters here. -/
theorem aggregate {a b : ℝ} (h : a ≤ b) : Trace a b := by
  have w := Trace.step Trace.initial (n:=1) (fun _ => 1) (fun _ => 0)
    (fun _ => a) (fun _ => 0) (fun _ => b) a 0 b 0
    (by simp) (by simp) (by simp) (by simp) (by simp) le_rfl le_rfl (by simpa)
  simpa using w

def join {d : EndData} {p : Params} {X T Z : ℝ}
    (pass : accepts d p h R k l = true) (w : Outline d p h R k l X T Z) :
    Join (p.fee X T Z) := by
  simp only [accepts,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨pa,pb⟩,sa⟩,sb⟩,pc⟩ := pass
  have x := (account w.left pa sa le_rfl).1
  have y := (account w.right pb sb le_rfl).1
  have first : k=0 → w.s.c.w=1 ∧ w.s.c.ix true=R := by
    rintro rfl
    exact start w.left
  have flag : k=0 → w.f=false := by
    rintro rfl
    exact empty w.left
  have t := closing pc w.foot w.f first flag w.v w.close
  exact {
    n := 1
    w := fun _ => 1
    A := fun _ => d.A.credit w.s w.f
    B := fun _ => d.B.credit w.t (!w.f)
    C := fun _ => w.v.charge w.s.c.val w.t.c.val
    x := w.a
    y := w.b
    z := w.v.charge w.s.c.val w.t.c.val
    a := d.A.credit w.s w.f
    b := d.B.credit w.t (!w.f)
    limit := -1
    left := aggregate x
    right := aggregate y
    split := w.identity
    positive := by simp
    mass := by simp
    lp := by simp
    rp := by simp
    close := by simp
    rows := fun _ => t
    sign := by norm_num
  }

structure Plan where
  half : ℕ
  R : ℕ
  slope : ℤ
  cap : ℕ
  low : ℕ
  high : ℕ

def Plan.test (g : Plan) (side endpt : Bool) : Params :=
  ⟨if side then (if endpt then g.cap else 460) else (if endpt then 460 else 333),
   if side then g.high else g.low,g.cap⟩

abbrev Bank := ℕ → Bool → Bool → EndData

def full (m : ℕ) (g : ℕ → Plan) (D : Bank) : Bool :=
  (List.range (m/2+1)).all fun k =>
    [false,true].all fun side => [false,true].all fun endpt =>
      accepts (D k side endpt) ((g k).test side endpt) (g k).half (g k).R k (m-k)

theorem exhaustive {m : ℕ} {g : ℕ → Plan} {D : Bank} (pass : full m g D = true)
    (hk : 2*k ≤ m) (s e : Bool) :
    accepts (D k s e) ((g k).test s e) (g k).half (g k).R k (m-k) = true := by
  simp only [full,List.all_eq_true] at pass
  have mem (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  exact pass k (List.mem_range.mpr (by omega)) s (mem s) e (mem e)

def Profiles (m : ℕ) (g : ℕ → Plan) (D : Bank) (k : ℕ) (X T Z : ℝ) :=
  ∀ s e : Bool, Outline (D k s e) ((g k).test s e) (g k).half (g k).R k (m-k) X T Z

theorem split {m : ℕ} {g : ℕ → Plan} {D : Bank} (pass : full m g D = true)
    (hk : 2*k ≤ m) {X T Z : ℝ} (profiles : Profiles m g D k X T Z) (hx : 1/3 ≤ X) :
    ∃ s : Bool, (((g k).test s false).beta:ℝ)/1000 ≤ X ∧
      X ≤ (((g k).test s true).beta:ℝ)/1000 := by
  have h := (endpoint (exhaustive pass hk false false) (profiles false false)).2
  rcases le_total X (460/1000) with a | a
  · exact ⟨false,by norm_num [Plan.test]; linarith only [hx],by simpa [Plan.test] using a⟩
  · exact ⟨true,by simpa [Plan.test] using a,h⟩

/-- Arbitrary finite grid. Both traces and both negative upper bounds
are derived from the checked arrays. -/
theorem impossible {m : ℕ} {g : ℕ → Plan} {D : Bank} (pass : full m g D = true)
    (hk : 2*k ≤ m) {X T Z q : ℝ} (profiles : Profiles m g D k X T Z)
    (hx : 1/3 ≤ X) (support : 0 ≤ 4*X-3*q) (hT : 0 < T)
    (area : 3*T*q=3*T*X-Z) : False := by
  obtain ⟨s,lo,hi⟩ := split pass hk profiles hx
  exact Shadow.conflict (η:=(((g k).test s false).eta:ℝ)/1000*unit)
    support hT area lo hi
    (join (exhaustive pass hk s false) (profiles s false))
    (join (exhaustive pass hk s true) (profiles s true))

theorem fromFan {m : ℕ} {g : ℕ → Plan} {D : Bank} (pass : full m g D = true)
    (hk : 2*k ≤ m)
    (f : Fan) (u : Form) (q : ℝ) (cut : Footprint (u.eval f.tip.p) (u.eval f.base) q)
    {n : ℕ} (d x y : Fin n → ℝ) (hT : 0 < ∑ i, d i)
    {X : ℝ} (center : u.eval f.centroid.p=X)
    (mom : 3*(∑ i, d i)*q=∑ i, d i*(X+(X-x i)+(X-y i))) (hx : 1/3 ≤ X)
    (profiles : Profiles m g D k X (∑ i, d i) (∑ i, d i*(x i+y i))) : False := by
  obtain ⟨s,lo,hi⟩ := split pass hk profiles hx
  exact Shadow.rawConflict (η:=(((g k).test s false).eta:ℝ)/1000*unit)
    f u q cut d x y hT center mom lo hi
    (join (exhaustive pass hk s false) (profiles s false))
    (join (exhaustive pass hk s true) (profiles s true))

/-- The remaining geometry is explicit: a rooted outline must be
represented by a pair of trails with the stated moment identity. -/
theorem fromPyramid {m : ℕ} {g : ℕ → Plan} {D : Bank} (pass : full m g D = true)
    {ι κ : Type} [Fintype κ] [Nonempty κ] {v : ι → V} {adj : ι → ι → Prop}
    (r : Rim v κ) (f : Fan)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z = 0 ∨ v j = f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j)
    (L : ℕ → Form) (out : P)
    (cut : ∀ i, Footprint ((L i).eval f.tip.p) ((L i).eval f.base) ((L i).eval out))
    (link : Rooted r f.centroid → ∃ i n, 2*i ≤ m ∧
      ∃ d x y : Fin n → ℝ, 0 < (∑ j, d j) ∧
        1/3 ≤ (L i).eval f.centroid.p ∧
        3*(∑ j, d j)*(L i).eval out = ∑ j, d j*
          ((L i).eval f.centroid.p+((L i).eval f.centroid.p-x j)+((L i).eval f.centroid.p-y j)) ∧
        Nonempty (Profiles m g D i ((L i).eval f.centroid.p) (∑ j, d j)
          (∑ j, d j*(x j+y j)))) : False := by
  have root := (rawPyramidBridge r f proper levels one L out cut).1
  obtain ⟨i,n,hi,d,x,y,hT,hx,mom,⟨w⟩⟩ := link root
  exact fromFan pass hi f (L i) _ (cut i) d x y hT rfl mom hx w

theorem padded {a b n : ℕ} (short : a ≤ b) (fits : a+b ≤ n) :
    2*a ≤ n ∧ b ≤ n-a ∧ a+(n-a)=n := by omega

end
end Mesh
