import Audit
namespace Halin
open Tree
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def table (xs : List (Edge × C)) : Paint := fun e => (xs.lookup e).getD 0
def Pressure (e : Input) (i : I) := ∀ b : C, 3 ≤ b.val → Long e.ext base i b
def OpenRow (e : Input) (i : I) := ∀ j, i ≠ j → e.ext.has base (e.ext.p i) (base j)
def Six := node (node (node leaf leaf) leaf) (node leaf (node leaf leaf))

-- (((xx)x)(x(x(xx))))   451125343143154312452
def tEzero := (node (node (node leaf leaf) leaf) (node leaf (node leaf (node leaf leaf))))
def fEzero : Paint := table
   [((0,1),3),((0,2),4),((1,3),0),((1,4),1),
    ((3,7),4),((3,8),2),((7,8),3),((4,8),0),
    ((4,5),3),((2,5),2),((2,6),0),((5,13),4),
    ((6,13),3),((6,14),2),((13,29),0),((14,29),1),
    ((14,30),3),((29,30),4)]
def Ezero : Input where
  tree := tEzero
  nontrivial := by decide
  f := fEzero
  c := base
  inj := base_inj
  valid := old_ok _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pressureEzero : ∀ i : I, Pressure Ezero i := by
  have h : ∀ i : I, ∀ b : C, 3 ≤ b.val → tEzero.deep true fEzero i b = true := by decide +kernel
  exact fun i b hb => (deep_iff tEzero true fEzero i b).mp (h i b hb)

-- ((xx)(x(x(xx))))   231534314524132452
def tEone := (node (node leaf leaf) (node leaf (node leaf (node leaf leaf))))
def fEone : Paint := table
   [((0,1),1),((0,2),2),((1,3),4),((1,4),2),
    ((3,4),3),((4,5),0),((2,5),3),((2,6),4),
    ((5,13),1),((6,13),3),((6,14),0),((13,29),2),
    ((14,29),1),((14,30),3),((29,30),4)]
def Eone : Input where
  tree := tEone
  nontrivial := by decide
  f := fEone
  c := base
  inj := base_inj
  valid := old_ok _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pressureEone : ∀ i : I, i ≠ 0 → Pressure Eone i := by
  have h : ∀ i : I, i ≠ 0 → ∀ b : C, 3 ≤ b.val → tEone.deep true fEone i b = true := by decide +kernel
  exact fun i ne b hb => (deep_iff tEone true fEone i b).mp (h i ne b hb)
theorem openEone : OpenRow Eone 0 := by
  have h : ∀ k : I, (0:I) ≠ k → tEone.hit true fEone (tEone.ports true 0) (base k) = true := by decide +kernel
  exact fun k ne => (hit_iff tEone true fEone _ _).mp (h k ne)

-- (((xx)x)(x(x(xx))))   451214353253112445132
def tEtwo := (node (node (node leaf leaf) leaf) (node leaf (node leaf (node leaf leaf))))
def fEtwo : Paint := table
   [((0,1),3),((0,2),4),((1,3),1),((1,4),0),
    ((3,7),3),((3,8),2),((7,8),4),((4,8),1),
    ((4,5),4),((2,5),2),((2,6),0),((5,13),0),
    ((6,13),1),((6,14),3),((13,29),3),((14,29),4),
    ((14,30),0),((29,30),2)]
def Etwo : Input where
  tree := tEtwo
  nontrivial := by decide
  f := fEtwo
  c := base
  inj := base_inj
  valid := old_ok _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pressureEtwo : ∀ i : I, i ≠ 1 → Pressure Etwo i := by
  have h : ∀ i : I, i ≠ 1 → ∀ b : C, 3 ≤ b.val → tEtwo.deep true fEtwo i b = true := by decide +kernel
  exact fun i ne b hb => (deep_iff tEtwo true fEtwo i b).mp (h i ne b hb)
theorem openEtwo : OpenRow Etwo 1 := by
  have h : ∀ k : I, (1:I) ≠ k → tEtwo.hit true fEtwo (tEtwo.ports true 1) (base k) = true := by decide +kernel
  exact fun k ne => (hit_iff tEtwo true fEtwo _ _).mp (h k ne)

-- (((xx)x)(x(x(xx))))   451132513421235312452
def tEthree := (node (node (node leaf leaf) leaf) (node leaf (node leaf (node leaf leaf))))
def fEthree : Paint := table
   [((0,1),3),((0,2),4),((1,3),0),((1,4),2),
    ((3,7),1),((3,8),4),((7,8),0),((4,8),3),
    ((4,5),1),((2,5),0),((2,6),1),((5,13),2),
    ((6,13),4),((6,14),2),((13,29),0),((14,29),1),
    ((14,30),3),((29,30),4)]
def Ethree : Input where
  tree := tEthree
  nontrivial := by decide
  f := fEthree
  c := base
  inj := base_inj
  valid := old_ok _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pressureEthree : ∀ i : I, i ≠ 2 → Pressure Ethree i := by
  have h : ∀ i : I, i ≠ 2 → ∀ b : C, 3 ≤ b.val → tEthree.deep true fEthree i b = true := by decide +kernel
  exact fun i ne b hb => (deep_iff tEthree true fEthree i b).mp (h i ne b hb)
theorem openEthree : OpenRow Ethree 2 := by
  have h : ∀ k : I, (2:I) ≠ k → tEthree.hit true fEthree (tEthree.ports true 2) (base k) = true := by decide +kernel
  exact fun k ne => (hit_iff tEthree true fEthree _ _).mp (h k ne)

-- (((xx)x)(x(xx)))   321421532414534123
def tA := (node (node (node leaf leaf) leaf) (node leaf (node leaf leaf)))
def fA : Paint := table
   [((0,1),2),((0,2),1),((1,3),3),((1,4),1),
    ((3,7),0),((3,8),4),((7,8),2),((4,8),3),
    ((4,5),0),((2,5),3),((2,6),4),((5,13),2),
    ((6,13),3),((6,14),0),((13,14),1)]
theorem profileA : Profile (Six.inside fA) (fun i j => i = 2 ∧ j = 1) := by
  have h := profile_ok tA fA (fun i j => decide (i = 2 ∧ j = 1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [decide_eq_true_eq] at h; exact h

-- (((xx)x)(x(xx)))   321541432213445123
def tB := (node (node (node leaf leaf) leaf) (node leaf (node leaf leaf)))
def fB : Paint := table
   [((0,1),2),((0,2),1),((1,3),4),((1,4),3),
    ((3,7),0),((3,8),3),((7,8),2),((4,8),1),
    ((4,5),0),((2,5),2),((2,6),3),((5,13),3),
    ((6,13),4),((6,14),0),((13,14),1)]
theorem profileB : Profile (Six.inside fB) (fun i j => i = 1 ∧ j = 2) := by
  have h := profile_ok tB fB (fun i j => decide (i = 1 ∧ j = 2))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [decide_eq_true_eq] at h; exact h

-- (((xx)x)((xx)(xx)))   321421532414523514123
def tSone := (node (node (node leaf leaf) leaf) (node (node leaf leaf) (node leaf leaf)))
def fSone : Paint := table
   [((0,1),2),((0,2),1),((1,3),3),((1,4),1),
    ((3,7),0),((3,8),4),((7,8),2),((4,8),3),
    ((4,11),0),((2,5),3),((2,6),4),((5,11),1),
    ((5,12),2),((11,12),4),((12,13),0),((6,13),3),
    ((6,14),0),((13,14),1)]
theorem strictSone : Strict (tSone.inside fSone) := by
  have h := profile_ok tSone fSone (fun _ _ => false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [Bool.false_eq_true] at h; exact h

-- (((xx)x)(x((xx)x)))   321421532414524131523
def tStwo := (node (node (node leaf leaf) leaf) (node leaf (node (node leaf leaf) leaf)))
def fStwo : Paint := table
   [((0,1),2),((0,2),1),((1,3),3),((1,4),1),
    ((3,7),0),((3,8),4),((7,8),2),((4,8),3),
    ((4,5),0),((2,5),3),((2,6),4),((5,27),1),
    ((6,13),3),((6,14),0),((13,27),2),((13,28),0),
    ((27,28),4),((14,28),1)]
theorem strictStwo : Strict (tStwo.inside fStwo) := by
  have h := profile_ok tStwo fStwo (fun _ _ => false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [Bool.false_eq_true] at h; exact h

-- (((xx)x)(x(x(xx))))   321421532414523254123
def tSthree := (node (node (node leaf leaf) leaf) (node leaf (node leaf (node leaf leaf))))
def fSthree : Paint := table
   [((0,1),2),((0,2),1),((1,3),3),((1,4),1),
    ((3,7),0),((3,8),4),((7,8),2),((4,8),3),
    ((4,5),0),((2,5),3),((2,6),4),((5,13),1),
    ((6,13),2),((6,14),1),((13,29),4),((14,29),3),
    ((14,30),0),((29,30),1)]
theorem strictSthree : Strict (tSthree.inside fSthree) := by
  have h := profile_ok tSthree fSthree (fun _ _ => false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [Bool.false_eq_true] at h; exact h

-- (((xx)(xx))(x(xx)))   321541432123513445123
def tRone := (node (node (node leaf leaf) (node leaf leaf)) (node leaf (node leaf leaf)))
def fRone : Paint := table
   [((0,1),2),((0,2),1),((1,3),4),((1,4),3),
    ((3,7),0),((3,8),3),((7,8),2),((8,9),0),
    ((4,9),1),((4,10),2),((9,10),4),((5,10),0),
    ((2,5),2),((2,6),3),((5,13),3),((6,13),4),
    ((6,14),0),((13,14),1)]
theorem strictRone : Strict (tRone.inside fRone) := by
  have h := profile_ok tRone fRone (fun _ _ => false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [Bool.false_eq_true] at h; exact h

-- (((x(xx))x)(x(xx)))   321541432125313445123
def tRtwo := (node (node (node leaf (node leaf leaf)) leaf) (node leaf (node leaf leaf)))
def fRtwo : Paint := table
   [((0,1),2),((0,2),1),((1,3),4),((1,4),3),
    ((3,7),0),((3,8),3),((7,17),2),((8,17),0),
    ((8,18),1),((17,18),4),((4,18),2),((4,5),0),
    ((2,5),2),((2,6),3),((5,13),3),((6,13),4),
    ((6,14),0),((13,14),1)]
theorem strictRtwo : Strict (tRtwo.inside fRtwo) := by
  have h := profile_ok tRtwo fRtwo (fun _ _ => false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [Bool.false_eq_true] at h; exact h

-- ((((xx)x)x)(x(xx)))   321543214325313445123
def tRthree := (node (node (node (node leaf leaf) leaf) leaf) (node leaf (node leaf leaf)))
def fRthree : Paint := table
   [((0,1),2),((0,2),1),((1,3),4),((1,4),3),
    ((3,7),2),((3,8),1),((7,15),0),((7,16),3),
    ((15,16),2),((8,16),4),((4,8),2),((4,5),0),
    ((2,5),2),((2,6),3),((5,13),3),((6,13),4),
    ((6,14),0),((13,14),1)]
theorem strictRthree : Strict (tRthree.inside fRthree) := by
  have h := profile_ok tRthree fRthree (fun _ _ => false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [Bool.false_eq_true] at h; exact h

end Halin
