import CoreMinor
namespace Wave.SOS
def unitZ (i : T3) : Triple := fun j => if i=j then 1 else 0
def nontriv (b : Triple) : Bool := decide (b 0≠0 ∨ b 1≠0 ∨ b 2≠0)
def edgeZ (i j : T3) (c d : Int) : Triple :=
  fun h => if h=i then c else if h=j then d else 0
def pairIJ : List T9 := [(0,1),(0,2),(1,2)]
def distinctIJ : List T9 := [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
def crossZ (u v : Triple) : Triple :=
  three (u 1*v 2-u 2*v 1) (u 2*v 0-u 0*v 2) (u 0*v 1-u 1*v 0)
def mixZ (b x v : Triple) := crossZ (fun i => b i*x i) v

abbrev Duo := Triple × Triple
abbrev Job := Duo × Duo × Angle
def jobF (p : Job) := pairF p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2
def selfJob (a : Duo) (u : Angle) : Job := (a,a,u)
def swapJob (a : Duo) : Job := (a,(a.2,a.1),bare)
def axials : List Duo := distinctIJ.map fun p => (unitZ p.1,unitZ p.2)
def pairData (b : Triple) (i j : T3) (p c : Int) : Duo :=
  (edgeZ i j c p, edgeZ i j (p*b j) (-c*b i))
def smallPairs (b : Triple) (L : List (Int × Int)) : List (Duo × T3) :=
  pairIJ.flatMap fun t =>
    if b t.1=0 ∧ b t.2=0 then []
    else L.map fun p => (pairData b t.1 t.2 p.1 p.2,t.2)
def allPairs : List Duo → List Job
  | [] => []
  | a::as => (as.map fun d => (a,d,bare)) ++ allPairs as

def wings (b : Triple) : List Duo :=
  [1,2,4].flatMap fun s => [1,2,4].flatMap fun t => [-1,0,1].flatMap fun r =>
    let x := three 2 s t
    let y := mixZ b x (three r 1 (-1))
    if nontriv y then [(x,y)] else []
def fixed5 : List (Int × Int) := [(1,1),(1,2),(2,1),(1,4),(4,1)]
def angles4 : List Angle :=
  [three 0 0 2,three 0 2 0,three 0 2 2,three 0 0 1]
def seeds7 : List Triple :=
  [unitZ 0,unitZ 1,unitZ 2,three 1 0 1,three 1 0 (-1),three 0 1 1,three 0 1 (-1)]
def seeds3 : List Triple := [unitZ 0,unitZ 1,three 1 1 0]
def side (j : T3) (u : Nat) : Angle := fun i => if i=j then u else 0
def fan (b : Triple) : List Job :=
  seeds3.flatMap fun s => ([1,2] : List Int).flatMap fun c =>
  seeds7.flatMap fun v =>
    let x := three (s 0) (s 1) c
    let y := mixZ b x v
    if nontriv y then angles4.map (selfJob (x,y)) else []
def jobs (k : Nat) (b : Triple) : List Job :=
  let a := axials ++ (smallPairs b [(1,2),(1,1),(2,1)]).map Prod.fst
  let base := allPairs a ++ (a ++ wings b).map swapJob
  if k=5 then base else base ++
      ((smallPairs b fixed5).flatMap fun p => [1,2].map fun u => selfJob p.1 (side p.2 u)) ++ fan b

def absZ (u : Int) : Int := (u.natAbs:Int)
def atWeight (y : List Int) (i : Nat) := absZ (y[i]?.getD 0)
def tests (k : Nat) (b : Triple) : List Form :=
  lossList ++ triples.map (minorF b) ++ (jobs k b).map jobF
def capProgram (k : Nat) (d step fee R l h P : Int) (b : Triple) (r : Int) (u y : List Int) :=
  let obj := baseF (fee*10^19) ++ timesF (-(10^24)) (traceF true)
  let cutF := baseF P ++ timesF (-step) (traceF false)
  let angleF := timesF R (specG d l h b) ++ baseF ((l+d/2)*(h+d/2)*r*dotZ b b)
  let remF := combo ((y.drop 2).map absZ) (tests k b)
  timesF R (obj ++ combo u (projList ++ commList) ++ timesF (-(atWeight y 0)) cutF ++
    timesF (-1) remF) ++ timesF (-(atWeight y 1)) angleF
def checkCap (k : Nat) (d step fee R l h P : Int) (b : Triple) (r : Int) (u y : List Int) :=
  test (item (brew k (capProgram k d step fee R l h P b r u y)))
end Wave.SOS
