import FirstSixChecker

/-! Machine-generated explicit zero-division certificate covering all 69 `(two, G)`
profiles of `a22886/low-dim-ASEP-APPT`, Lemma `lem:six-check` (`checks/first_six.py`).
Every profile is verified purely by kernel reduction (`rfl`); zero `native_decide`,
zero `Lean.ofReduceBool`, zero `sorry`, zero custom axioms. -/
namespace Qutrit.FirstSix.Cert
open Qutrit.FirstSix

def profiles : List (Bool × List Nat) :=
  [(false, [1]), (false, [3]), (false, [4]), (false, [6]), (false, [1, 3]), (false, [1, 4]), (false, [1, 5]), (false, [1, 6]), (false, [2, 3]), (false, [2, 4]), (false, [2, 5]), (false, [2, 6]), (false, [3, 4]), (false, [3, 5]), (false, [3, 6]), (false, [4, 5]), (false, [4, 6]), (false, [5, 6]), (false, [1, 2, 3]), (false, [1, 2, 4]), (false, [1, 2, 5]), (false, [1, 2, 6]), (false, [1, 3, 4]), (false, [1, 3, 5]), (false, [1, 3, 6]), (false, [1, 4, 5]), (false, [1, 4, 6]), (false, [1, 5, 6]), (false, [2, 3, 4]), (false, [2, 3, 5]), (false, [2, 3, 6]), (false, [2, 4, 5]), (false, [2, 4, 6]), (false, [2, 5, 6]), (false, [3, 4, 5]), (false, [3, 4, 6]), (false, [3, 5, 6]), (false, [4, 5, 6]), (true, [6]), (true, [1, 6]), (true, [2, 6]), (true, [3, 6]), (true, [4, 6]), (true, [5, 6]), (true, [1, 2, 6]), (true, [1, 3, 6]), (true, [1, 4, 6]), (true, [1, 5, 6]), (true, [2, 3, 6]), (true, [2, 4, 6]), (true, [2, 5, 6]), (true, [3, 4, 6]), (true, [3, 5, 6]), (true, [4, 5, 6]), (true, [1, 2, 3, 6]), (true, [1, 2, 4, 6]), (true, [1, 2, 5, 6]), (true, [1, 3, 4, 6]), (true, [1, 3, 5, 6]), (true, [1, 4, 5, 6]), (true, [2, 3, 4, 6]), (true, [2, 3, 5, 6]), (true, [2, 4, 5, 6]), (true, [3, 4, 5, 6]), (true, [1, 2, 3, 4, 6]), (true, [1, 2, 3, 5, 6]), (true, [1, 2, 4, 5, 6]), (true, [1, 3, 4, 5, 6]), (true, [2, 3, 4, 5, 6])]

def tree_p00 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (6, 3715974, (.three false false 4615384))])
      (.dom1 4096 0 4096 13 0 [4848485]))
    (.dom1 8192 0 8192 10 0 [4444445]))

theorem ok_p00 : checkProfile false [1] tree_p00 = true := by rfl

def tree_p01 : CertTree :=
  (.split4
    .geom
    .geom
    (.dom1 0 0 8192 11 10 [9285715])
    (.prove 8192 0 8192 [(3, 8333333, (.gap 2 true false))]))

theorem ok_p01 : checkProfile false [3] tree_p01 = true := by rfl

def tree_p02 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.dom1 0 0 4096 10 6 [7068966])
      (.split4
        (.dom1 4096 0 2048 12 7 [7540984])
        (.dom1 6144 0 2048 15 8 [7751938])
        (.dom1 4096 0 2048 12 8 [7558140])
        (.dom1 6144 0 2048 16 9 [7794118])))
    (.split4
      (.dom1 8192 0 4096 13 7 [7586207])
      (.dom1 12288 0 4096 10 6 [7058824])
      (.split4
        (.dom1 8192 0 2048 15 9 [7781955])
        (.dom1 10240 0 2048 13 8 [7681160])
        (.prove 8192 0 2048 [(4, 7681159, (.gap 3 false false))])
        (.dom1 10240 0 2048 15 8 [7777778]))
      (.dom1 12288 0 4096 12 8 [7560976])))

theorem ok_p02 : checkProfile false [4] tree_p02 = true := by rfl

def tree_p03 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 5 4 [3333334])
    (.split4
      .geom
      (.dom1 4096 0 4096 9 0 [4230770])
      (.split4
        .geom
        .geom
        (.prove 0 0 2048 [(4, 4824561, (.gap 5 false false)), (6, 4824561, (.gap 5 false false))])
        (.dom1 2048 0 2048 13 0 [4883721]))
      (.dom1 4096 0 4096 11 0 [4545455]))
    (.dom1 8192 0 8192 5 4 [3333334]))

theorem ok_p03 : checkProfile false [6] tree_p03 = true := by rfl

def tree_p04 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (3, 4800000, (.gap 2 false false)), (6, 3715974, (.three false false 4615384))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (3, 7272727, (.gap 2 false false)), (6, 1759809, (.three false false 4137931))]))
    (.prove 8192 0 8192 [(3, 8333333, (.gap 2 true false))]))

theorem ok_p04 : checkProfile false [1, 3] tree_p04 = true := by rfl

def tree_p05 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (4, 4800000, (.gap 3 false false)), (6, 3715974, (.three false false 4615384))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (4, 6923076, (.gap 3 false false)), (6, 1759809, (.three false false 4137931))]))
    (.split4
      (.dom1 8192 0 4096 13 7 [4137932, 7586207])
      (.dom1 12288 0 4096 10 6 [3529412, 7058824])
      (.prove 8192 0 4096 [(1, 3529411, (.gap 0 false false)), (4, 7058823, (.gap 3 false false))])
      (.dom1 12288 0 4096 12 8 [3902440, 7560976])))

theorem ok_p05 : checkProfile false [1, 4] tree_p05 = true := by rfl

def tree_p06 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (4, 4800000, (.gap 4 false false)), (5, 4800000, (.gap 4 false false)), (6, 3715974, (.three false false 4615384))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (4, 5517241, (.gap 4 false false)), (5, 5517241, (.gap 4 false false)), (6, 1759809, (.three false false 4137931))]))
    (.dom1 8192 0 8192 12 4 [4444445, 5714286]))

theorem ok_p06 : checkProfile false [1, 5] tree_p06 = true := by rfl

def tree_p07 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 7 0 [3333334, 3333334])
    (.split4
      .geom
      (.dom1 4096 0 4096 11 0 [4615385, 4230770])
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (6, 4230769, (.gap 5 false false))])
      (.dom1 4096 0 4096 13 0 [4848485, 4545455]))
    (.dom1 8192 0 8192 10 0 [4444445, 3333334]))

theorem ok_p07 : checkProfile false [1, 6] tree_p07 = true := by rfl

def tree_p08 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.dom1 0 0 4096 7 7 [6206897, 7413794])
      (.dom1 4096 0 4096 10 10 [6896552, 9062501]))
    (.prove 8192 0 8192 [(2, 6666666, (.gap 1 true false)), (3, 8333333, (.gap 2 true false))]))

theorem ok_p08 : checkProfile false [2, 3] tree_p08 = true := by rfl

def tree_p09 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.dom1 0 0 4096 10 6 [6206897, 7068966])
      (.prove 4096 0 4096 [(2, 6060606, (.gap 1 false false)), (4, 6923076, (.gap 3 false false))]))
    (.split4
      (.split4
        .geom
        .geom
        (.prove 8192 0 2048 [(2, 6857142, (.gap 1 true false)), (4, 7017543, (.gap 3 true false))])
        (.prove 10240 0 2048 [(2, 7017543, (.gap 1 true false)), (4, 6560000, (.gap 3 true false))]))
      (.dom1 12288 0 4096 11 11 [7058824, 7058824])
      (.prove 8192 0 4096 [(2, 6666666, (.gap 1 false false)), (4, 7058823, (.gap 3 false false))])
      (.split4
        (.prove 12288 0 2048 [(2, 6913580, (.gap 1 true false)), (4, 6510067, (.gap 3 true false))])
        (.dom1 14336 0 2048 10 9 [6913581, 6913581])
        (.dom1 12288 0 2048 13 10 [6979866, 7560976])
        (.dom1 14336 0 2048 11 9 [6913581, 7175142]))))

theorem ok_p09 : checkProfile false [2, 4] tree_p09 = true := by rfl

def tree_p10 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.split4
        .geom
        .geom
        (.dom1 0 0 2048 10 4 [5619835, 5537191])
        (.dom1 2048 0 2048 13 5 [6153847, 5811966]))
      (.prove 4096 0 4096 [(2, 6060606, (.gap 1 false false)), (5, 5517241, (.gap 4 false false))]))
    (.split4
      (.split4
        .geom
        .geom
        (.prove 8192 0 2048 [(2, 6857142, (.gap 1 true false)), (5, 4824561, (.gap 4 true false))])
        (.prove 10240 0 2048 [(2, 7017543, (.gap 1 true false)), (5, 4160000, (.gap 4 true false))]))
      (.dom1 12288 0 4096 11 11 [7058824, 4411765])
      (.prove 8192 0 4096 [(2, 6666666, (.gap 1 false false)), (5, 4411764, (.gap 4 false false))])
      (.dom1 12288 0 4096 11 11 [7058824, 4634147])))

theorem ok_p10 : checkProfile false [2, 5] tree_p10 = true := by rfl

def tree_p11 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 3333334])
    (.split4
      .geom
      (.split4
        .geom
        .geom
        .geom
        (.prove 6144 0 2048 [(2, 6530612, (.gap 1 true false)), (6, 2413793, (.gap 5 true false))]))
      (.prove 0 0 4096 [(2, 4800000, (.gap 1 false false)), (6, 4230769, (.gap 5 false false))])
      (.prove 4096 0 4096 [(2, 6060606, (.gap 1 false false)), (6, 2758620, (.gap 5 false false))]))
    (.split4
      (.prove 8192 0 4096 [(2, 6666666, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))])
      (.dom1 12288 0 4096 11 11 [7058824, 1764706])
      (.split4
        (.prove 8192 0 2048 [(2, 6821705, (.gap 1 false false)), (6, 1840000, (.gap 5 false false))])
        (.prove 10240 0 2048 [(2, 6956521, (.gap 1 true false)), (6, 1275167, (.gap 5 true false))])
        (.prove 8192 0 2048 [(2, 6666666, (.gap 1 false false)), (6, 2246376, (.gap 5 false false))])
        (.dom1 10240 0 2048 10 10 [6993007, 2549020]))
      (.dom1 12288 0 4096 11 11 [7058824, 1764706])))

theorem ok_p11 : checkProfile false [2, 6] tree_p11 = true := by rfl

def tree_p12 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.dom1 0 0 4096 10 6 [7413794, 7068966])
      (.prove 4096 0 4096 [(3, 7272727, (.gap 2 false false)), (4, 6923076, (.gap 3 false false))]))
    (.prove 8192 0 8192 [(3, 8333333, (.gap 2 true false))]))

theorem ok_p12 : checkProfile false [3, 4] tree_p12 = true := by rfl

def tree_p13 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.split4
        .geom
        .geom
        (.dom1 0 0 2048 10 4 [6239670, 5537191])
        (.dom1 2048 0 2048 13 5 [7350428, 5811966]))
      (.prove 4096 0 4096 [(3, 7272727, (.gap 2 false false)), (5, 5517241, (.gap 4 false false))]))
    (.prove 8192 0 8192 [(3, 8333333, (.gap 2 true false))]))

theorem ok_p13 : checkProfile false [3, 5] tree_p13 = true := by rfl

def tree_p14 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 13 7 [8333334, 3333334])
    (.split4
      .geom
      (.split4
        .geom
        .geom
        .geom
        (.prove 6144 0 2048 [(3, 8061224, (.gap 2 true false)), (6, 2413793, (.gap 5 true false))]))
      (.split4
        .geom
        .geom
        (.prove 0 0 2048 [(3, 4955752, (.gap 2 false false)), (6, 4824561, (.gap 5 false false))])
        (.prove 2048 0 2048 [(3, 6201550, (.gap 2 false false)), (6, 4444444, (.gap 5 false false))]))
      (.prove 4096 0 4096 [(3, 7272727, (.gap 2 false false)), (6, 2758620, (.gap 5 false false))]))
    (.prove 8192 0 8192 [(3, 8333333, (.gap 2 true false)), (6, 0, (.gap 5 true false))]))

theorem ok_p14 : checkProfile false [3, 6] tree_p14 = true := by rfl

def tree_p15 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.split4
        .geom
        .geom
        (.dom1 0 0 2048 10 4 [6157025, 5537191])
        (.dom1 2048 0 2048 13 5 [7016130, 5811966]))
      (.prove 4096 0 4096 [(4, 6923076, (.gap 3 false false)), (5, 5517241, (.gap 4 false false))]))
    (.split4
      (.dom1 8192 0 4096 13 7 [7586207, 5517242])
      (.dom1 12288 0 4096 10 6 [7058824, 4411765])
      (.split4
        (.prove 8192 0 2048 [(4, 7440000, (.gap 3 false false)), (5, 5040000, (.gap 4 false false))])
        (.dom1 10240 0 2048 13 8 [7681160, 5144928])
        (.prove 8192 0 2048 [(4, 7681159, (.gap 3 false false)), (5, 5144927, (.gap 4 false false))])
        (.dom1 10240 0 2048 15 8 [7777778, 5172414]))
      (.dom1 12288 0 4096 12 8 [7560976, 4634147])))

theorem ok_p15 : checkProfile false [4, 5] tree_p15 = true := by rfl

def tree_p16 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 8 7 [6666667, 3333334])
    (.split4
      .geom
      (.split4
        .geom
        .geom
        .geom
        (.dom1 6144 0 2048 15 7 [7589286, 3577982]))
      (.split4
        .geom
        .geom
        (.prove 0 0 2048 [(4, 4955752, (.gap 3 false false)), (6, 4824561, (.gap 5 false false))])
        (.prove 2048 0 2048 [(4, 6124031, (.gap 3 false false)), (6, 4444444, (.gap 5 false false))]))
      (.prove 4096 0 4096 [(4, 6923076, (.gap 3 false false)), (6, 2758620, (.gap 5 false false))]))
    (.split4
      (.dom1 8192 0 4096 13 7 [7586207, 3333334])
      (.dom1 12288 0 4096 10 6 [7058824, 1764706])
      (.split4
        (.prove 8192 0 2048 [(4, 7440000, (.gap 3 false false)), (6, 1840000, (.gap 5 false false))])
        (.dom1 10240 0 2048 13 8 [7681160, 2246377])
        (.prove 8192 0 2048 [(4, 7681159, (.gap 3 false false)), (6, 2246376, (.gap 5 false false))])
        (.dom1 10240 0 2048 15 8 [7777778, 2549020]))
      (.dom1 12288 0 4096 12 8 [7560976, 1764706])))

theorem ok_p16 : checkProfile false [4, 6] tree_p16 = true := by rfl

def tree_p17 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 7 5 [5000001, 3333334])
    (.split4
      .geom
      (.split4
        .geom
        .geom
        .geom
        (.dom1 6144 0 2048 12 5 [5779817, 3577982]))
      (.split4
        .geom
        .geom
        (.prove 0 0 2048 [(4, 4955752, (.gap 4 false false)), (5, 4955752, (.gap 4 false false)), (6, 4824561, (.gap 5 false false))])
        (.prove 2048 0 2048 [(4, 5503875, (.gap 4 false false)), (5, 5503875, (.gap 4 false false)), (6, 4444444, (.gap 5 false false))]))
      (.split4
        (.split4
          .geom
          .geom
          (.prove 4096 0 1024 [(4, 5804988, (.gap 4 false false)), (5, 5804988, (.gap 4 false false)), (6, 4066666, (.gap 5 false false))])
          (.split4
            (.prove 5120 0 512 [(4, 5837451, (.gap 4 false false)), (5, 5837451, (.gap 4 false false)), (6, 3904448, (.gap 5 false false))])
            (.dom1 5632 0 512 13 5 [5843117, 3964782])
            (.prove 5120 0 512 [(4, 5842405, (.gap 4 false false)), (5, 5842405, (.gap 4 false false)), (6, 3964781, (.gap 5 false false))])
            (.dom1 5632 0 512 13 5 [5844293, 4017626])))
        (.dom1 6144 0 2048 13 5 [5826087, 3852460])
        (.split4
          (.prove 4096 0 1024 [(4, 5794768, (.gap 4 false false)), (5, 5794768, (.gap 4 false false)), (6, 4171907, (.gap 5 false false))])
          (.split4
            (.prove 5120 0 512 [(4, 5835850, (.gap 4 false false)), (5, 5835850, (.gap 4 false false)), (6, 4017625, (.gap 5 false false))])
            (.dom1 5632 0 512 13 5 [5842406, 4063445])
            (.prove 5120 0 512 [(4, 5823960, (.gap 4 false false)), (5, 5823960, (.gap 4 false false)), (6, 4063444, (.gap 5 false false))])
            (.dom1 5632 0 512 14 5 [5835851, 4102690]))
          (.prove 4096 0 1024 [(4, 5757575, (.gap 4 false false)), (5, 5757575, (.gap 4 false false)), (6, 4249011, (.gap 5 false false))])
          (.prove 5120 0 1024 [(4, 5766423, (.gap 4 false false)), (5, 5766423, (.gap 4 false false)), (6, 3945841, (.gap 5 false false))]))
        (.dom1 6144 0 2048 13 5 [5819673, 4014599])))
    (.dom1 8192 0 8192 11 5 [5714286, 3333334]))

theorem ok_p17 : checkProfile false [5, 6] tree_p17 = true := by rfl

def tree_p18 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (2, 4800000, (.gap 1 false false)), (3, 4800000, (.gap 2 false false)), (6, 3715974, (.three false false 4615384))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (2, 6060606, (.gap 1 false false)), (3, 7272727, (.gap 2 false false)), (6, 1759809, (.three false false 4137931))]))
    (.prove 8192 0 8192 [(2, 6666666, (.gap 1 true false)), (3, 8333333, (.gap 2 true false))]))

theorem ok_p18 : checkProfile false [1, 2, 3] tree_p18 = true := by rfl

def tree_p19 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (2, 4800000, (.gap 1 false false)), (4, 4800000, (.gap 3 false false)), (6, 3715974, (.three false false 4615384))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (2, 6060606, (.gap 1 false false)), (4, 6923076, (.gap 3 false false)), (6, 1759809, (.three false false 4137931))]))
    (.split4
      (.split4
        .geom
        .geom
        (.prove 8192 0 2048 [(1, 3508771, (.gap 0 true false)), (2, 6857142, (.gap 1 true false)), (4, 7017543, (.gap 3 true false))])
        (.prove 10240 0 2048 [(2, 7017543, (.gap 1 true false)), (4, 6560000, (.gap 3 true false))]))
      (.dom1 12288 0 4096 11 11 [3529412, 7058824, 7058824])
      (.prove 8192 0 4096 [(1, 3529411, (.gap 0 false false)), (2, 6666666, (.gap 1 false false)), (4, 7058823, (.gap 3 false false))])
      (.split4
        (.prove 12288 0 2048 [(2, 6913580, (.gap 1 true false)), (4, 6510067, (.gap 3 true false))])
        (.dom1 14336 0 2048 10 9 [3456791, 6913581, 6913581])
        (.dom1 12288 0 2048 13 10 [3902440, 6979866, 7560976])
        (.dom1 14336 0 2048 11 9 [3615820, 6913581, 7175142]))))

theorem ok_p19 : checkProfile false [1, 2, 4] tree_p19 = true := by rfl

def tree_p20 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (2, 4800000, (.gap 1 false false)), (5, 4800000, (.gap 4 false false)), (6, 3715974, (.three false false 4615384))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (2, 6060606, (.gap 1 false false)), (5, 5517241, (.gap 4 false false)), (6, 1759809, (.three false false 4137931))]))
    (.split4
      (.split4
        .geom
        .geom
        (.prove 8192 0 2048 [(1, 3508771, (.gap 0 true false)), (2, 6857142, (.gap 1 true false)), (5, 4824561, (.gap 4 true false))])
        (.prove 10240 0 2048 [(2, 7017543, (.gap 1 true false)), (5, 4160000, (.gap 4 true false))]))
      (.dom1 12288 0 4096 11 11 [3529412, 7058824, 4411765])
      (.prove 8192 0 4096 [(1, 3529411, (.gap 0 false false)), (2, 6666666, (.gap 1 false false)), (5, 4411764, (.gap 4 false false))])
      (.split4
        (.prove 12288 0 2048 [(2, 6913580, (.gap 1 true false)), (5, 3691275, (.gap 4 true false))])
        (.dom1 14336 0 2048 10 9 [3456791, 6913581, 3888889])
        (.dom1 12288 0 2048 12 9 [3902440, 6979866, 4634147])
        (.dom1 14336 0 2048 10 9 [3615820, 6913581, 4011300]))))

theorem ok_p20 : checkProfile false [1, 2, 5] tree_p20 = true := by rfl

def tree_p21 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 6666667, 3333334])
    (.split4
      .geom
      (.split4
        .geom
        .geom
        .geom
        (.prove 6144 0 2048 [(1, 3809523, (.gap 0 true false)), (2, 6530612, (.gap 1 true false)), (6, 2413793, (.gap 5 true false))]))
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (2, 4800000, (.gap 1 false false)), (6, 4230769, (.gap 5 false false))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (2, 6060606, (.gap 1 false false)), (6, 2758620, (.gap 5 false false))]))
    (.split4
      (.prove 8192 0 4096 [(2, 6666666, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))])
      (.dom1 12288 0 4096 11 11 [3529412, 7058824, 1764706])
      (.split4
        (.prove 8192 0 2048 [(1, 3840000, (.gap 0 false false)), (2, 6821705, (.gap 1 false false)), (6, 1840000, (.gap 5 false false))])
        (.prove 10240 0 2048 [(1, 3529411, (.gap 0 true false)), (2, 6956521, (.gap 1 true false)), (6, 1275167, (.gap 5 true false))])
        (.prove 8192 0 2048 [(1, 4057971, (.gap 0 false false)), (2, 6666666, (.gap 1 false false)), (6, 2246376, (.gap 5 false false))])
        (.split4
          (.prove 10240 0 1024 [(1, 3909249, (.gap 0 false false)), (2, 6884681, (.gap 1 false false)), (6, 1797556, (.gap 5 false false))])
          (.prove 11264 0 1024 [(1, 3758389, (.gap 0 false false)), (2, 6910299, (.gap 1 false false)), (6, 1342281, (.gap 5 false false))])
          (.prove 10240 0 1024 [(1, 3986710, (.gap 0 false false)), (2, 6797385, (.gap 1 false false)), (6, 1976744, (.gap 5 false false))])
          (.dom1 11264 0 1024 13 9 [4044234, 6916803, 2132702])))
      (.split4
        (.split4
          (.dom1 12288 0 1024 12 11 [3655537, 7058824, 1764706])
          (.dom1 13312 0 1024 10 10 [3501684, 7003368, 1313132])
          (.dom1 12288 0 1024 12 10 [3758390, 7029877, 1528999])
          (.dom1 13312 0 1024 11 10 [3607086, 7003368, 1313132]))
        (.dom1 14336 0 2048 10 9 [3456791, 6913581, 864198])
        (.dom1 12288 0 2048 12 9 [3902440, 6979866, 1707318])
        (.dom1 14336 0 2048 10 9 [3615820, 6913581, 864198]))))

theorem ok_p21 : checkProfile false [1, 2, 6] tree_p21 = true := by rfl

def tree_p22 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (3, 4800000, (.gap 2 false false)), (4, 4800000, (.gap 3 false false)), (6, 3715974, (.three false false 4615384))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (3, 7272727, (.gap 2 false false)), (4, 6923076, (.gap 3 false false)), (6, 1759809, (.three false false 4137931))]))
    (.prove 8192 0 8192 [(3, 8333333, (.gap 2 true false))]))

theorem ok_p22 : checkProfile false [1, 3, 4] tree_p22 = true := by rfl

def tree_p23 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (3, 4800000, (.gap 2 false false)), (5, 4800000, (.gap 4 false false)), (6, 3715974, (.three false false 4615384))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (3, 7272727, (.gap 2 false false)), (5, 5517241, (.gap 4 false false)), (6, 1759809, (.three false false 4137931))]))
    (.prove 8192 0 8192 [(3, 8333333, (.gap 2 true false))]))

theorem ok_p23 : checkProfile false [1, 3, 5] tree_p23 = true := by rfl

def tree_p24 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 8333334, 3333334])
    (.split4
      .geom
      (.split4
        .geom
        .geom
        .geom
        (.prove 6144 0 2048 [(1, 3809523, (.gap 0 true false)), (3, 8061224, (.gap 2 true false)), (6, 2413793, (.gap 5 true false))]))
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (3, 4800000, (.gap 2 false false)), (6, 4230769, (.gap 5 false false))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (3, 7272727, (.gap 2 false false)), (6, 2758620, (.gap 5 false false))]))
    (.prove 8192 0 8192 [(3, 8333333, (.gap 2 true false)), (6, 0, (.gap 5 true false))]))

theorem ok_p24 : checkProfile false [1, 3, 6] tree_p24 = true := by rfl

def tree_p25 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (4, 4800000, (.gap 3 false false)), (5, 4800000, (.gap 4 false false)), (6, 3715974, (.three false false 4615384))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (4, 6923076, (.gap 3 false false)), (5, 5517241, (.gap 4 false false)), (6, 1759809, (.three false false 4137931))]))
    (.split4
      (.dom1 8192 0 4096 13 7 [4137932, 7586207, 5517242])
      (.dom1 12288 0 4096 10 6 [3529412, 7058824, 4411765])
      (.prove 8192 0 4096 [(1, 3529411, (.gap 0 false false)), (4, 7058823, (.gap 3 false false)), (5, 4411764, (.gap 4 false false))])
      (.dom1 12288 0 4096 12 8 [3902440, 7560976, 4634147])))

theorem ok_p25 : checkProfile false [1, 4, 5] tree_p25 = true := by rfl

def tree_p26 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 8 7 [3333334, 6666667, 3333334])
    (.split4
      .geom
      (.split4
        .geom
        .geom
        .geom
        (.dom1 6144 0 2048 15 7 [4403670, 7589286, 3577982]))
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (4, 4800000, (.gap 3 false false)), (6, 4230769, (.gap 5 false false))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (4, 6923076, (.gap 3 false false)), (6, 2758620, (.gap 5 false false))]))
    (.split4
      (.dom1 8192 0 4096 13 7 [4137932, 7586207, 3333334])
      (.dom1 12288 0 4096 10 6 [3529412, 7058824, 1764706])
      (.prove 8192 0 4096 [(1, 3529411, (.gap 0 false false)), (4, 7058823, (.gap 3 false false)), (6, 882352, (.gap 5 false false))])
      (.dom1 12288 0 4096 12 8 [3902440, 7560976, 1764706])))

theorem ok_p26 : checkProfile false [1, 4, 6] tree_p26 = true := by rfl

def tree_p27 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 7 5 [3333334, 5000001, 3333334])
    (.split4
      .geom
      (.split4
        .geom
        .geom
        .geom
        (.dom1 6144 0 2048 12 5 [4403670, 5779817, 3577982]))
      (.prove 0 0 4096 [(1, 4615384, (.gap 0 false false)), (4, 4800000, (.gap 4 false false)), (5, 4800000, (.gap 4 false false)), (6, 4230769, (.gap 5 false false))])
      (.prove 4096 0 4096 [(1, 4137931, (.gap 0 false false)), (4, 5517241, (.gap 4 false false)), (5, 5517241, (.gap 4 false false)), (6, 2758620, (.gap 5 false false))]))
    (.dom1 8192 0 8192 12 4 [4444445, 5714286, 3333334]))

theorem ok_p27 : checkProfile false [1, 5, 6] tree_p27 = true := by rfl

def tree_p28 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.dom1 0 0 4096 10 6 [6206897, 7413794, 7068966])
      (.prove 4096 0 4096 [(2, 6060606, (.gap 1 false false)), (3, 7272727, (.gap 2 false false)), (4, 6923076, (.gap 3 false false))]))
    (.prove 8192 0 8192 [(2, 6666666, (.gap 1 true false)), (3, 8333333, (.gap 2 true false))]))

theorem ok_p28 : checkProfile false [2, 3, 4] tree_p28 = true := by rfl

def tree_p29 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.split4
        .geom
        .geom
        (.dom1 0 0 2048 10 4 [5619835, 6239670, 5537191])
        (.dom1 2048 0 2048 13 5 [6153847, 7350428, 5811966]))
      (.prove 4096 0 4096 [(2, 6060606, (.gap 1 false false)), (3, 7272727, (.gap 2 false false)), (5, 5517241, (.gap 4 false false))]))
    (.prove 8192 0 8192 [(2, 6666666, (.gap 1 true false)), (3, 8333333, (.gap 2 true false))]))

theorem ok_p29 : checkProfile false [2, 3, 5] tree_p29 = true := by rfl

def tree_p30 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 8333334, 3333334])
    (.split4
      .geom
      (.prove 4096 0 4096 [(2, 5714285, (.gap 1 true false)), (3, 6666666, (.gap 2 true false)), (6, 2307692, (.gap 5 true false))])
      (.prove 0 0 4096 [(2, 4800000, (.gap 1 false false)), (3, 4800000, (.gap 2 false false)), (6, 4230769, (.gap 5 false false))])
      (.prove 4096 0 4096 [(2, 6060606, (.gap 1 false false)), (3, 7272727, (.gap 2 false false)), (6, 2758620, (.gap 5 false false))]))
    (.prove 8192 0 8192 [(2, 6666666, (.gap 1 true false)), (3, 8333333, (.gap 2 true false)), (6, 0, (.gap 5 true false))]))

theorem ok_p30 : checkProfile false [2, 3, 6] tree_p30 = true := by rfl

def tree_p31 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.split4
        .geom
        .geom
        (.dom1 0 0 2048 10 4 [5619835, 6157025, 5537191])
        (.dom1 2048 0 2048 13 5 [6153847, 7016130, 5811966]))
      (.prove 4096 0 4096 [(2, 6060606, (.gap 1 false false)), (4, 6923076, (.gap 3 false false)), (5, 5517241, (.gap 4 false false))]))
    (.split4
      (.prove 8192 0 4096 [(2, 6666666, (.gap 1 true false)), (4, 5862068, (.gap 3 true false)), (5, 3793103, (.gap 4 true false))])
      (.dom1 12288 0 4096 11 11 [7058824, 7058824, 4411765])
      (.prove 8192 0 4096 [(2, 6666666, (.gap 1 false false)), (4, 7058823, (.gap 3 false false)), (5, 4411764, (.gap 4 false false))])
      (.split4
        (.prove 12288 0 2048 [(2, 6913580, (.gap 1 true false)), (4, 6510067, (.gap 3 true false)), (5, 3691275, (.gap 4 true false))])
        (.dom1 14336 0 2048 10 9 [6913581, 6913581, 3888889])
        (.dom1 12288 0 2048 13 10 [6979866, 7560976, 4634147])
        (.dom1 14336 0 2048 11 9 [6913581, 7175142, 4011300]))))

theorem ok_p31 : checkProfile false [2, 4, 5] tree_p31 = true := by rfl

def tree_p32 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 6666667, 3333334])
    (.split4
      .geom
      (.prove 4096 0 4096 [(2, 5714285, (.gap 1 true false)), (4, 6190476, (.gap 3 true false)), (6, 2307692, (.gap 5 true false))])
      (.prove 0 0 4096 [(2, 4800000, (.gap 1 false false)), (4, 4800000, (.gap 3 false false)), (6, 4230769, (.gap 5 false false))])
      (.prove 4096 0 4096 [(2, 6060606, (.gap 1 false false)), (4, 6923076, (.gap 3 false false)), (6, 2758620, (.gap 5 false false))]))
    (.split4
      (.prove 8192 0 4096 [(2, 6666666, (.gap 1 true false)), (4, 5862068, (.gap 3 true false)), (6, 1764705, (.gap 5 true false))])
      (.dom1 12288 0 4096 11 11 [7058824, 7058824, 1764706])
      (.prove 8192 0 4096 [(2, 6666666, (.gap 1 false false)), (4, 7058823, (.gap 3 false false)), (6, 882352, (.gap 5 false false))])
      (.split4
        (.prove 12288 0 2048 [(2, 6913580, (.gap 1 true false)), (4, 6510067, (.gap 3 true false)), (6, 864197, (.gap 5 true false))])
        (.dom1 14336 0 2048 10 9 [6913581, 6913581, 864198])
        (.dom1 12288 0 2048 13 10 [6979866, 7560976, 1707318])
        (.dom1 14336 0 2048 11 9 [6913581, 7175142, 864198]))))

theorem ok_p32 : checkProfile false [2, 4, 6] tree_p32 = true := by rfl

def tree_p33 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 5000001, 3333334])
    (.split4
      .geom
      (.prove 4096 0 4096 [(2, 5714285, (.gap 1 true false)), (5, 5000000, (.gap 4 true false)), (6, 2307692, (.gap 5 true false))])
      (.prove 0 0 4096 [(2, 4800000, (.gap 1 false false)), (5, 4800000, (.gap 4 false false)), (6, 4230769, (.gap 5 false false))])
      (.prove 4096 0 4096 [(2, 6060606, (.gap 1 false false)), (5, 5517241, (.gap 4 false false)), (6, 2758620, (.gap 5 false false))]))
    (.split4
      (.prove 8192 0 4096 [(2, 6666666, (.gap 1 true false)), (5, 3793103, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))])
      (.dom1 12288 0 4096 11 11 [7058824, 4411765, 1764706])
      (.prove 8192 0 4096 [(2, 6666666, (.gap 1 false false)), (5, 4411764, (.gap 4 false false)), (6, 882352, (.gap 5 false false))])
      (.dom1 12288 0 4096 11 11 [7058824, 4634147, 1764706])))

theorem ok_p33 : checkProfile false [2, 5, 6] tree_p33 = true := by rfl

def tree_p34 : CertTree :=
  (.split4
    .geom
    .geom
    (.split4
      .geom
      .geom
      (.split4
        .geom
        .geom
        (.dom1 0 0 2048 10 4 [6239670, 6157025, 5537191])
        (.dom1 2048 0 2048 13 5 [7350428, 7016130, 5811966]))
      (.prove 4096 0 4096 [(3, 7272727, (.gap 2 false false)), (4, 6923076, (.gap 3 false false)), (5, 5517241, (.gap 4 false false))]))
    (.prove 8192 0 8192 [(3, 8333333, (.gap 2 true false))]))

theorem ok_p34 : checkProfile false [3, 4, 5] tree_p34 = true := by rfl

def tree_p35 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 13 7 [8333334, 6666667, 3333334])
    (.split4
      .geom
      (.split4
        .geom
        .geom
        .geom
        (.prove 6144 0 2048 [(3, 8061224, (.gap 2 true false)), (4, 7142857, (.gap 3 true false)), (6, 2413793, (.gap 5 true false))]))
      (.split4
        .geom
        .geom
        (.prove 0 0 2048 [(3, 4955752, (.gap 2 false false)), (4, 4955752, (.gap 3 false false)), (6, 4824561, (.gap 5 false false))])
        (.prove 2048 0 2048 [(3, 6201550, (.gap 2 false false)), (4, 6124031, (.gap 3 false false)), (6, 4444444, (.gap 5 false false))]))
      (.prove 4096 0 4096 [(3, 7272727, (.gap 2 false false)), (4, 6923076, (.gap 3 false false)), (6, 2758620, (.gap 5 false false))]))
    (.prove 8192 0 8192 [(3, 8333333, (.gap 2 true false)), (6, 0, (.gap 5 true false))]))

theorem ok_p35 : checkProfile false [3, 4, 6] tree_p35 = true := by rfl

def tree_p36 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 13 7 [8333334, 5000001, 3333334])
    (.split4
      .geom
      (.split4
        .geom
        .geom
        .geom
        (.prove 6144 0 2048 [(3, 8061224, (.gap 2 true false)), (5, 5333333, (.gap 4 true false)), (6, 2413793, (.gap 5 true false))]))
      (.split4
        .geom
        .geom
        (.prove 0 0 2048 [(3, 4955752, (.gap 2 false false)), (5, 4955752, (.gap 4 false false)), (6, 4824561, (.gap 5 false false))])
        (.prove 2048 0 2048 [(3, 6201550, (.gap 2 false false)), (5, 5503875, (.gap 4 false false)), (6, 4444444, (.gap 5 false false))]))
      (.prove 4096 0 4096 [(3, 7272727, (.gap 2 false false)), (5, 5517241, (.gap 4 false false)), (6, 2758620, (.gap 5 false false))]))
    (.prove 8192 0 8192 [(3, 8333333, (.gap 2 true false)), (6, 0, (.gap 5 true false))]))

theorem ok_p36 : checkProfile false [3, 5, 6] tree_p36 = true := by rfl

def tree_p37 : CertTree :=
  (.split4
    .geom
    (.dom1 8192 0 8192 8 7 [6666667, 5000001, 3333334])
    (.split4
      .geom
      (.split4
        .geom
        .geom
        .geom
        (.prove 6144 0 2048 [(4, 7142857, (.gap 3 true false)), (5, 5333333, (.gap 4 true false)), (6, 2413793, (.gap 5 true false))]))
      (.split4
        .geom
        .geom
        (.prove 0 0 2048 [(4, 4955752, (.gap 3 false false)), (5, 4955752, (.gap 4 false false)), (6, 4824561, (.gap 5 false false))])
        (.prove 2048 0 2048 [(4, 6124031, (.gap 3 false false)), (5, 5503875, (.gap 4 false false)), (6, 4444444, (.gap 5 false false))]))
      (.prove 4096 0 4096 [(4, 6923076, (.gap 3 false false)), (5, 5517241, (.gap 4 false false)), (6, 2758620, (.gap 5 false false))]))
    (.split4
      (.dom1 8192 0 4096 13 7 [7586207, 5517242, 3333334])
      (.dom1 12288 0 4096 10 6 [7058824, 4411765, 1764706])
      (.split4
        (.prove 8192 0 2048 [(4, 7440000, (.gap 3 false false)), (5, 5040000, (.gap 4 false false)), (6, 1840000, (.gap 5 false false))])
        (.dom1 10240 0 2048 13 8 [7681160, 5144928, 2246377])
        (.prove 8192 0 2048 [(4, 7681159, (.gap 3 false false)), (5, 5144927, (.gap 4 false false)), (6, 2246376, (.gap 5 false false))])
        (.dom1 10240 0 2048 15 8 [7777778, 5172414, 2549020]))
      (.dom1 12288 0 4096 12 8 [7560976, 4634147, 1764706])))

theorem ok_p37 : checkProfile false [4, 5, 6] tree_p37 = true := by rfl

def tree_p38 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 5 4 [3333334])
    .geom
    (.dom1 4096 0 16384 11 0 [4545455])
    .geom
    (.dom1 8192 0 16384 5 4 [3333334]))

theorem ok_p38 : checkProfile true [6] tree_p38 = true := by rfl

def tree_p39 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 7 0 [3333334, 3333334])
    .geom
    (.dom1 4096 0 16384 13 0 [4848485, 4545455])
    .geom
    (.dom1 8192 0 16384 10 0 [4444445, 3333334]))

theorem ok_p39 : checkProfile true [1, 6] tree_p39 = true := by rfl

def tree_p40 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.split8
          (.split8
            .geom
            .geom
            .geom
            .geom
            .geom
            .geom
            (.dom1 7056 8960 10000 9 8 [6760564, 3027683])
            (.dom1 7056 9632 10816 9 8 [6760564, 3027683]))
          (.split8
            .geom
            .geom
            .geom
            .geom
            .geom
            .geom
            (.dom1 7056 10304 11664 9 8 [6760564, 3027683])
            (.dom1 7056 10976 12544 9 8 [6760564, 3027683]))
          (.prove 7168 7168 10816 [(2, 6716049, (.gap 1 true true)), (6, 1797235, (.gap 5 true true))])
          (.split8
            .geom
            .geom
            (.dom1 7680 8448 10464 9 9 [6879722, 3001820])
            (.dom1 7680 9088 11136 9 9 [6879722, 3001820])
            (.dom1 7168 9792 11664 9 9 [6832084, 2981221])
            (.dom1 7168 10464 12544 9 9 [6832084, 2981221])
            (.prove 7680 9280 11328 [(2, 6816568, (.gap 1 true true)), (6, 1576285, (.gap 5 true true))])
            (.dom2 7680 9952 12032 11 10 [7018795, 2370664]))
          .geom
          .geom
          (.prove 7744 8704 10816 [(2, 6840301, (.gap 1 false true)), (6, 1797235, (.gap 5 false true))])
          (.split8
            .geom
            .geom
            (.dom2 7744 10112 11664 11 10 [7035114, 2211497])
            (.dom2 7744 10816 12544 11 10 [7020287, 1995038])
            .geom
            .geom
            .geom
            .geom))
        (.split8
          (.dom2 6400 10752 14400 10 10 [7012351, 2194504])
          (.dom2 6400 12032 16128 10 9 [6913680, 1814249])
          (.split8
            .geom
            .geom
            (.dom1 7680 9728 11808 9 9 [6879722, 3001820])
            (.dom1 7680 10368 12480 9 9 [6879722, 3001820])
            (.dom1 7168 11136 13248 9 9 [6832084, 2981221])
            (.dom1 7168 11808 13952 9 9 [6832084, 2981221])
            (.dom2 7680 10624 12736 10 10 [6996088, 2166953])
            (.dom2 7680 11296 13440 10 10 [6959502, 1963063]))
          (.dom2 7168 11008 15360 10 9 [6944337, 2237825])
          .geom
          .geom
          (.dom2 7744 11520 14400 10 10 [6989476, 1867092])
          (.dom2 7744 12928 16384 10 9 [6902038, 1438945])))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(2, 6492423, (.gap 1 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(2, 6281975, (.gap 1 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(2, 6492423, (.gap 1 true false)), (6, 2285298, (.gap 5 true false))])
          (.split8
            .geom
            .geom
            .geom
            .geom
            .geom
            (.prove 9216 5472 7424 [(2, 6471091, (.gap 1 true false)), (6, 2728291, (.gap 5 true false))])
            .geom
            (.prove 9728 4960 6912 [(2, 6366203, (.gap 1 true false)), (6, 2631578, (.gap 5 true false))]))
          (.prove 9216 4736 8704 [(2, 6295012, (.gap 1 true false)), (6, 2631578, (.gap 5 true false))]))
        (.split8
          .geom
          .geom
          (.prove 9216 6912 8064 [(2, 6608902, (.gap 1 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 9216 8064 9216 [(2, 6654871, (.gap 1 true false)), (6, 2829181, (.gap 5 true false))])
          (.prove 8192 6912 11008 [(2, 6608902, (.gap 1 true false)), (6, 1910582, (.gap 5 true false))])
          (.split8
            .geom
            .geom
            (.prove 8704 8064 10144 [(2, 6699319, (.gap 1 true false)), (6, 2449627, (.gap 5 true false))])
            (.prove 8704 8640 10752 [(2, 6704488, (.gap 1 true false)), (6, 2271228, (.gap 5 true false))])
            (.dom2 8192 9536 11648 10 9 [6913606, 2766465])
            (.dom2 8192 10144 12288 9 9 [6880716, 2587404])
            (.prove 8704 9024 11136 [(2, 6778064, (.gap 1 true false)), (6, 2031392, (.gap 5 true false))])
            (.dom2 8704 9632 11776 9 9 [6873509, 2789821]))
          (.prove 9216 5888 9984 [(2, 6458358, (.gap 1 true false)), (6, 2356906, (.gap 5 true false))])
          (.prove 9216 7040 11264 [(2, 6544296, (.gap 1 true false)), (6, 1976744, (.gap 5 true false))]))
        (.prove 10240 5120 7680 [(2, 6373165, (.gap 1 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(2, 6616805, (.gap 1 true false)), (6, 2246376, (.gap 5 true false))])
        (.split8
          (.prove 8192 6144 10112 [(2, 6594360, (.gap 1 true true)), (6, 1903950, (.gap 5 true true))])
          (.split8
            (.prove 8192 7936 9952 [(2, 6823027, (.gap 1 true false)), (6, 2185869, (.gap 5 true false))])
            (.prove 8192 8576 10624 [(2, 6856390, (.gap 1 true false)), (6, 1985001, (.gap 5 true false))])
            (.prove 8704 7424 9440 [(2, 6764293, (.gap 1 true false)), (6, 2412121, (.gap 5 true false))])
            (.prove 8704 8064 10112 [(2, 6809131, (.gap 1 true false)), (6, 2211496, (.gap 5 true false))])
            (.prove 8192 8768 10816 [(2, 6879721, (.gap 1 true false)), (6, 1797235, (.gap 5 true false))])
            (.dom2 8192 9440 11520 10 10 [7011177, 2588798])
            (.prove 8704 8256 10304 [(2, 6855386, (.gap 1 true false)), (6, 2028414, (.gap 5 true false))])
            (.prove 8704 8928 11008 [(2, 6884253, (.gap 1 true false)), (6, 1813565, (.gap 5 true false))]))
          (.prove 9216 5120 9088 [(2, 6400000, (.gap 1 true false)), (6, 2365131, (.gap 5 true false))])
          (.prove 9216 6400 10496 [(2, 6597938, (.gap 1 true false)), (6, 1941987, (.gap 5 true false))])
          (.prove 8192 7680 10816 [(2, 6815584, (.gap 1 true true)), (6, 1797235, (.gap 5 true true))])
          (.split8
            (.dom1 8192 9600 11664 10 9 [6948969, 2698413])
            (.dom1 8192 10304 12416 10 9 [6948969, 2698413])
            (.prove 8704 9088 11168 [(2, 6924355, (.gap 1 true false)), (6, 1637178, (.gap 5 true false))])
            (.dom2 8704 9792 11904 10 10 [7016566, 2439244])
            (.dom1 8464 10432 11664 10 9 [6949062, 2640915])
            (.dom1 8464 11168 12544 10 9 [6949062, 2640915])
            (.dom1 8704 9920 11664 10 10 [6989878, 2535734])
            (.dom1 8704 10656 12544 10 10 [6989878, 2535734]))
          (.prove 9216 6656 10752 [(2, 6677367, (.gap 1 true true)), (6, 1807566, (.gap 5 true true))])
          (.split8
            (.prove 9216 8576 10656 [(2, 6884469, (.gap 1 true false)), (6, 1869713, (.gap 5 true false))])
            (.prove 9216 9280 11392 [(2, 6908444, (.gap 1 true false)), (6, 1641135, (.gap 5 true false))])
            (.prove 9728 8064 10144 [(2, 6836368, (.gap 1 true false)), (6, 2100155, (.gap 5 true false))])
            (.prove 9728 8768 10880 [(2, 6872048, (.gap 1 true false)), (6, 1870836, (.gap 5 true false))])
            (.prove 9216 9408 11520 [(2, 6945239, (.gap 1 true true)), (6, 1543653, (.gap 5 true true))])
            (.dom2 9216 10144 12288 11 10 [7022661, 2287921])
            (.prove 9728 8896 11008 [(2, 6910343, (.gap 1 true false)), (6, 1710024, (.gap 5 true false))])
            (.dom2 9728 9632 11776 10 10 [7013812, 2507458])))
        (.split8
          (.split8
            (.prove 8192 9216 11296 [(2, 6857142, (.gap 1 true false)), (6, 1783398, (.gap 5 true false))])
            (.dom2 8192 9856 11968 10 9 [6954738, 2568845])
            (.prove 8704 8704 10784 [(2, 6833797, (.gap 1 true false)), (6, 2009083, (.gap 5 true false))])
            (.dom2 8704 9344 11456 10 9 [6949492, 2777671])
            (.dom2 8192 10112 12224 10 10 [6992666, 2385467])
            (.dom2 8192 10784 12928 10 10 [6963370, 2180963])
            (.dom2 8704 9600 11712 10 10 [6983332, 2600593])
            (.dom2 8704 10272 12416 10 10 [6961468, 2396283]))
          (.split8
            (.dom2 8192 10496 12640 10 9 [6925659, 2377092])
            (.dom2 8192 11136 13312 9 9 [6884925, 2185339])
            (.dom2 8704 9984 12128 10 9 [6919803, 2586408])
            (.dom2 8704 10624 12800 9 9 [6885672, 2394281])
            (.dom2 8192 11456 13632 10 9 [6921365, 1976792])
            (.dom2 8192 12128 14336 9 9 [6873264, 1774186])
            (.dom2 8704 10944 13120 10 9 [6926311, 2191374])
            (.dom2 8704 11616 13824 9 9 [6879527, 1987252]))
          (.split8
            (.prove 9216 8192 10272 [(2, 6789250, (.gap 1 true false)), (6, 2232504, (.gap 5 true false))])
            (.prove 9216 8832 10944 [(2, 6806020, (.gap 1 true false)), (6, 2028990, (.gap 5 true false))])
            (.prove 9728 7680 9760 [(2, 6736842, (.gap 1 true false)), (6, 2452916, (.gap 5 true false))])
            (.prove 9728 8320 10432 [(2, 6763974, (.gap 1 true false)), (6, 2249244, (.gap 5 true false))])
            (.prove 9216 9088 11200 [(2, 6862188, (.gap 1 true false)), (6, 1825854, (.gap 5 true false))])
            (.dom2 9216 9760 11904 10 9 [6953461, 2608318])
            (.prove 9728 8576 10688 [(2, 6823385, (.gap 1 true false)), (6, 2051169, (.gap 5 true false))])
            (.prove 9728 9248 11392 [(2, 6834784, (.gap 1 true false)), (6, 1834432, (.gap 5 true false))]))
          (.split8
            (.dom2 9216 9472 11616 10 9 [6913456, 2791922])
            (.dom2 9216 10112 12288 9 9 [6880846, 2600170])
            (.prove 9728 8960 11104 [(2, 6773595, (.gap 1 true false)), (6, 2045034, (.gap 5 true false))])
            (.dom2 9728 9600 11776 9 9 [6873509, 2802334])
            (.dom2 9216 10432 12608 10 9 [6925738, 2403440])
            (.dom2 9216 11104 13312 9 9 [6885391, 2198475])
            (.dom2 9728 9920 12096 10 9 [6919328, 2612320])
            (.dom2 9728 10592 12800 9 9 [6885975, 2407246]))
          (.dom2 8192 10496 14400 11 10 [7020156, 2302443])
          (.dom2 8192 11904 16384 10 9 [6914007, 1867591])
          (.split8
            (.dom2 9216 9984 12128 10 10 [6991479, 2439595])
            (.dom2 9216 10688 12864 10 10 [6963846, 2221553])
            (.prove 9728 9472 11616 [(2, 6886397, (.gap 1 true false)), (6, 1641510, (.gap 5 true false))])
            (.dom2 9728 10176 12352 10 10 [6961019, 2436312])
            (.dom2 9216 10880 13056 10 10 [6996117, 2056658])
            (.dom2 9216 11616 13824 10 9 [6954416, 1825863])
            (.dom2 9728 10368 12544 10 10 [6996149, 2276586])
            (.dom2 9728 11104 13312 10 10 [6962071, 2045035]))
          (.dom2 9216 10880 15360 10 9 [6949054, 2290151]))
        (.split8
          (.split8
            .geom
            (.prove 10240 5248 7232 [(2, 6426370, (.gap 1 true false)), (6, 2423924, (.gap 5 true false))])
            .geom
            .geom
            .geom
            (.prove 10240 6048 8064 [(2, 6577748, (.gap 1 true false)), (6, 2314007, (.gap 5 true false))])
            .geom
            (.prove 10752 5536 7552 [(2, 6483534, (.gap 1 true false)), (6, 2208835, (.gap 5 true false))]))
          (.prove 10240 5376 9472 [(2, 6422520, (.gap 1 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(2, 6501922, (.gap 1 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(2, 6689825, (.gap 1 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(2, 6501922, (.gap 1 true false)), (6, 1976967, (.gap 5 true false))])
          (.split8
            (.prove 10240 7552 9632 [(2, 6779790, (.gap 1 true false)), (6, 2196589, (.gap 5 true false))])
            (.prove 10240 8256 10368 [(2, 6827801, (.gap 1 true false)), (6, 2098587, (.gap 5 true false))])
            (.prove 10752 7040 9120 [(2, 6714510, (.gap 1 true false)), (6, 2096219, (.gap 5 true false))])
            (.prove 10752 7744 9856 [(2, 6775448, (.gap 1 true false)), (6, 2096219, (.gap 5 true false))])
            (.prove 10240 8384 10496 [(2, 6867409, (.gap 1 true false)), (6, 1941987, (.gap 5 true false))])
            (.prove 10240 9120 11264 [(2, 6897897, (.gap 1 true false)), (6, 1698703, (.gap 5 true false))])
            (.prove 10752 7872 9984 [(2, 6816157, (.gap 1 true false)), (6, 1976967, (.gap 5 true false))])
            (.prove 10752 8608 10752 [(2, 6859077, (.gap 1 true false)), (6, 1927985, (.gap 5 true false))]))
          (.split8
            .geom
            (.prove 11264 5824 7872 [(2, 6537696, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            .geom
            (.prove 11776 6624 7360 [(2, 6672454, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            .geom
            (.prove 11264 6624 8704 [(2, 6672454, (.gap 1 true false)), (6, 1874119, (.gap 5 true false))])
            .geom
            (.split8
              .geom
              (.prove 11776 6736 7776 [(2, 6689492, (.gap 1 true false)), (6, 1876908, (.gap 5 true false))])
              .geom
              (.dom1 12032 7144 7520 11 11 [7066009, 1876909])
              (.dom1 11776 6768 7808 11 11 [7068045, 1932075])
              (.dom1 11776 7144 8192 11 11 [7068045, 1932075])
              (.dom1 12032 6512 7552 11 11 [7066009, 1876909])
              (.dom1 12032 6888 7936 11 11 [7066009, 1876909])))
          (.split8
            (.prove 11264 6528 8608 [(2, 6640347, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11264 7232 9344 [(2, 6714767, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11776 7360 8096 [(2, 6756340, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11776 8096 8832 [(2, 6812322, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11264 7360 9472 [(2, 6756340, (.gap 1 true false)), (6, 1874119, (.gap 5 true false))])
            (.prove 11264 8096 10240 [(2, 6812322, (.gap 1 true false)), (6, 1874119, (.gap 5 true false))])
            (.prove 11776 6848 8960 [(2, 6687749, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))])
            (.prove 11776 7584 9728 [(2, 6757389, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))])))
        (.split8
          (.prove 10240 6656 10880 [(2, 6574295, (.gap 1 true false)), (6, 1966918, (.gap 5 true false))])
          (.split8
            (.prove 10240 8448 10592 [(2, 6733857, (.gap 1 true false)), (6, 2262047, (.gap 5 true false))])
            (.dom2 10240 9088 11264 9 9 [6869178, 3000080])
            (.dom2 10752 9408 10080 9 9 [6878360, 2817308])
            (.dom2 10752 10080 10752 9 9 [6859028, 2612921])
            (.prove 10240 9408 11584 [(2, 6802602, (.gap 1 true false)), (6, 1839612, (.gap 5 true false))])
            (.dom2 10240 10080 12288 9 9 [6880977, 2612921])
            (.prove 10752 8896 11072 [(2, 6769016, (.gap 1 true false)), (6, 2058667, (.gap 5 true false))])
            (.dom2 10752 9568 11776 9 9 [6873509, 2814830]))
          (.prove 11264 8448 9856 [(2, 6775184, (.gap 1 true false)), (6, 2208835, (.gap 5 true false))])
          (.dom2 11264 9856 11264 10 9 [6910300, 2701760])
          (.split8
            (.prove 10240 8960 11104 [(2, 6853195, (.gap 1 true false)), (6, 1868250, (.gap 5 true false))])
            (.dom2 10240 9664 11840 10 9 [6952036, 2647650])
            (.prove 10752 8448 10592 [(2, 6812492, (.gap 1 true false)), (6, 2093171, (.gap 5 true false))])
            (.prove 10752 9152 11328 [(2, 6828568, (.gap 1 true false)), (6, 1862312, (.gap 5 true false))])
            (.dom2 10240 9856 12032 10 10 [6989991, 2493500])
            (.dom2 10240 10592 12800 10 10 [6964188, 2262048])
            (.prove 10752 9344 11520 [(2, 6878785, (.gap 1 true false)), (6, 1684130, (.gap 5 true false))])
            (.dom2 10752 10080 12288 10 10 [6960428, 2476220]))
          (.split8
            (.dom2 10240 10368 12576 10 9 [6925773, 2429739])
            (.dom2 10240 11072 13312 9 9 [6885858, 2211602])
            (.dom2 10752 9856 12064 10 9 [6918806, 2638171])
            (.dom2 10752 10560 12800 9 9 [6886279, 2420198])
            (.dom2 10240 11328 13568 10 9 [6923441, 2030638])
            (.dom2 10240 12064 14336 9 9 [6873498, 1800900])
            (.dom2 10752 10816 13056 10 9 [6927392, 2244652])
            (.dom2 10752 11552 13824 9 9 [6880768, 2013767]))
          (.split8
            (.prove 11264 7936 10080 [(2, 6764042, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11264 8640 10816 [(2, 6791123, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11776 8832 9568 [(2, 6843732, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.dom2 11776 9568 10304 10 9 [6925063, 2686835])
            (.prove 11264 8832 11008 [(2, 6843732, (.gap 1 true false)), (6, 1874119, (.gap 5 true false))])
            (.dom2 11264 9568 11776 10 9 [6950711, 2686835])
            (.prove 11776 8320 10496 [(2, 6801115, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))])
            (.prove 11776 9056 11264 [(2, 6822100, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))]))
          (.split8
            (.prove 11264 9344 11552 [(2, 6798781, (.gap 1 true false)), (6, 1853355, (.gap 5 true false))])
            (.dom2 11264 10048 12288 9 9 [6881108, 2625658])
            (.dom2 11776 10304 11040 10 9 [6906825, 2455986])
            (.dom2 11776 11040 11776 9 9 [6873509, 2224718])
            (.dom2 11264 10304 12544 10 9 [6925763, 2455986])
            (.dom2 11264 11040 13312 9 9 [6886325, 2224718])
            (.dom2 11776 9792 12032 10 9 [6918236, 2663960])
            (.dom2 11776 10528 12800 9 9 [6886583, 2433138]))))
      .geom
      (.dom1 12288 6144 12288 11 11 [7058824, 1764706])
      .geom
      (.split8
        (.split8
          (.dom1 9216 9216 10816 10 10 [6985447, 2509882])
          (.dom1 9216 10752 12544 10 10 [6985447, 2509882])
          (.prove 9216 8192 10816 [(2, 6871165, (.gap 1 true true)), (6, 1797235, (.gap 5 true true))])
          (.prove 9216 9728 12544 [(2, 6934071, (.gap 1 true true)), (6, 1228070, (.gap 5 true true))])
          .geom
          .geom
          .geom
          .geom)
        (.dom2 9216 11264 16384 10 10 [7006370, 2132702])
        (.split8
          (.dom1 10240 7168 10816 11 11 [7063340, 2160001])
          (.dom1 10240 8704 12544 11 11 [7063340, 2160001])
          (.dom1 11264 6144 10368 11 11 [7067670, 1976968])
          (.dom1 11264 7680 12032 11 11 [7067670, 1976968])
          (.dom1 10816 8704 10816 11 10 [7032968, 1995038])
          (.dom1 10816 10368 12544 11 10 [7032968, 1995038])
          (.dom1 11264 7680 10816 11 10 [7037702, 1797557])
          (.dom1 11264 9344 12544 11 10 [7037702, 1797557]))
        (.split8
          (.dom1 10240 10240 14400 11 11 [7063340, 2160001])
          (.dom1 10240 11776 16384 11 11 [7063340, 2160001])
          (.dom1 11264 9216 13696 11 11 [7067670, 1976968])
          (.dom1 11264 10752 15360 11 11 [7067670, 1976968])
          (.dom1 10816 12032 14400 11 10 [7032968, 1995038])
          (.dom1 10816 13696 16384 11 10 [7032968, 1995038])
          (.dom1 11264 11008 14400 11 10 [7037702, 1797557])
          (.dom1 11264 12672 16384 11 10 [7037702, 1797557]))
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.dom1 12288 2048 16384 11 11 [7058824, 1764706])))

theorem ok_p40 : checkProfile true [2, 6] tree_p40 = true := by rfl

def tree_p41 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [8333334, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(3, 8163265, (.gap 2 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(3, 8163265, (.gap 2 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.dom1 9216 5760 6912 14 8 [8827752, 3014355])
          (.prove 8192 4608 8448 [(3, 7566924, (.gap 2 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(3, 8120699, (.gap 2 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(3, 7034566, (.gap 2 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(3, 7662804, (.gap 2 true false)), (6, 2631578, (.gap 5 true false))]))
        (.split8
          .geom
          .geom
          (.dom1 9216 6912 8064 14 8 [8827752, 3014355])
          (.dom1 9216 8064 9216 14 8 [8827752, 3014355])
          (.prove 8192 6912 11008 [(3, 8531750, (.gap 2 true false)), (6, 1910582, (.gap 5 true false))])
          (.prove 8192 8064 12288 [(3, 8578553, (.gap 2 true false)), (6, 1536000, (.gap 5 true false))])
          (.prove 9216 5888 9984 [(3, 8136170, (.gap 2 true false)), (6, 2356906, (.gap 5 true false))])
          (.prove 9216 7040 11264 [(3, 8511161, (.gap 2 true false)), (6, 1976744, (.gap 5 true false))]))
        (.dom1 10240 5120 7680 14 9 [9210527, 2631579])
        (.dom1 10240 7680 10240 14 9 [9210527, 2631579])
        (.prove 8192 5120 12544 [(3, 7811764, (.gap 2 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(3, 8728552, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(3, 7307692, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(3, 7955167, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(3, 8041836, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(3, 8617657, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(3, 8041836, (.gap 2 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(3, 8617657, (.gap 2 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(3, 7566924, (.gap 2 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(3, 8226868, (.gap 2 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(3, 7966804, (.gap 2 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(3, 8175182, (.gap 2 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(3, 8175182, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.split8
          (.prove 12288 5120 9344 [(3, 7811764, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 11008 [(3, 8477491, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 6656 8320 [(3, 8456755, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 8320 9984 [(3, 9029650, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 10816 [(3, 8456755, (.gap 2 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 12288 8320 12544 [(3, 9029650, (.gap 2 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 13312 5632 9984 [(3, 8041836, (.gap 2 true false)), (6, 864197, (.gap 5 true false))])
          (.prove 13312 7296 11776 [(3, 8706840, (.gap 2 true true)), (6, 864197, (.gap 5 true true))]))
        (.prove 12288 7168 16384 [(3, 8556149, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(3, 8641425, (.gap 2 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(3, 9513860, (.gap 2 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(3, 8641425, (.gap 2 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(3, 7811764, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(3, 9037227, (.gap 2 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p41 : checkProfile true [3, 6] tree_p41 = true := by rfl

def tree_p42 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 8 7 [6666667, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.dom1 6400 7168 12544 14 7 [7588889, 3483275])
        (.dom1 6400 9728 16384 14 7 [7588889, 3483275]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.dom1 8192 0 16384 13 7 [7586207, 3333334])
      .geom
      (.dom1 12288 6144 12288 10 6 [7058824, 1764706])
      .geom
      (.split8
        (.dom1 9216 8192 12544 14 8 [7748593, 2682927])
        (.dom1 9216 11264 16384 14 8 [7748593, 2682927])
        (.dom1 10240 6144 12544 13 8 [7681160, 2246377])
        (.dom1 10240 9216 16384 13 8 [7681160, 2246377])
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.dom1 12288 2048 16384 12 8 [7560976, 1764706])))

theorem ok_p42 : checkProfile true [4, 6] tree_p42 = true := by rfl

def tree_p43 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 7 5 [5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.dom1 6400 7168 12544 12 4 [5760855, 3483275])
        (.dom1 6400 9728 16384 12 4 [5760855, 3483275]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.dom1 8192 0 16384 11 5 [5714286, 3333334]))

theorem ok_p43 : checkProfile true [5, 6] tree_p43 = true := by rfl

def tree_p44 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 6666667, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.split8
          (.prove 6400 8192 10816 [(1, 3753178, (.gap 0 true true)), (2, 6581237, (.gap 1 true true)), (6, 1797235, (.gap 5 true true))])
          (.split8
            .geom
            .geom
            .geom
            .geom
            .geom
            .geom
            (.dom1 7056 10304 11664 12 7 [4146243, 6760564, 3027683])
            (.dom1 7056 10976 12544 12 7 [4146243, 6760564, 3027683]))
          (.prove 7168 7168 10816 [(1, 3753178, (.gap 0 true true)), (2, 6716049, (.gap 1 true true)), (6, 1797235, (.gap 5 true true))])
          (.split8
            .geom
            .geom
            (.prove 7680 8448 10464 [(1, 3809523, (.gap 0 true false)), (2, 6791995, (.gap 1 true false)), (6, 1956416, (.gap 5 true false))])
            (.prove 7680 9088 11136 [(1, 3809523, (.gap 0 true false)), (2, 6791995, (.gap 1 true false)), (6, 1756183, (.gap 5 true false))])
            (.prove 7168 9792 11664 [(1, 3749461, (.gap 0 true true)), (2, 6742925, (.gap 1 true true)), (6, 1518560, (.gap 5 true true))])
            (.split8
              .geom
              .geom
              (.dom1 7424 10464 11496 13 8 [4055409, 6825421, 2893598])
              (.dom1 7424 10800 11840 13 8 [4055409, 6825421, 2893598])
              (.dom1 7396 11152 11964 13 8 [4100970, 6797614, 2885434])
              (.dom1 7396 11496 12316 13 8 [4100970, 6797614, 2885434])
              (.dom1 7424 10896 11936 13 8 [4097192, 6832084, 2873564])
              (.dom1 7424 11240 12288 13 8 [4097192, 6832084, 2873564]))
            (.prove 7680 9280 11328 [(1, 3799927, (.gap 0 true true)), (2, 6816568, (.gap 1 true true)), (6, 1576285, (.gap 5 true true))])
            (.split8
              (.dom1 7680 10208 11240 13 8 [4020453, 6857805, 2875740])
              (.dom1 7680 10544 11584 13 8 [4020453, 6857805, 2875740])
              (.prove 7936 9952 10984 [(1, 3903785, (.gap 0 true false)), (2, 6849435, (.gap 1 true false)), (6, 1824312, (.gap 5 true false))])
              (.prove 7936 10288 11328 [(1, 3877052, (.gap 0 true false)), (2, 6849435, (.gap 1 true false)), (6, 1720373, (.gap 5 true false))])
              (.dom1 7680 10640 11680 13 8 [4062320, 6864007, 2809350])
              (.dom1 7680 10984 12032 13 8 [4062320, 6864007, 2809350])
              (.prove 7936 10384 11424 [(1, 3838553, (.gap 0 true false)), (2, 6857804, (.gap 1 true false)), (6, 1626730, (.gap 5 true false))])
              (.prove 7936 10728 11776 [(1, 3810761, (.gap 0 true false)), (2, 6857804, (.gap 1 true false)), (6, 1519974, (.gap 5 true false))])))
          .geom
          .geom
          (.prove 7744 8704 10816 [(1, 3753178, (.gap 0 false true)), (2, 6840301, (.gap 1 false true)), (6, 1797235, (.gap 5 false true))])
          (.split8
            .geom
            .geom
            (.prove 7744 10112 11664 [(1, 3749461, (.gap 0 true true)), (2, 6840301, (.gap 1 true true)), (6, 1518560, (.gap 5 true true))])
            (.split8
              (.dom1 7744 11072 12056 13 8 [4093199, 6868117, 2792667])
              (.dom1 7744 11424 12416 13 8 [4093199, 6868117, 2792667])
              (.prove 7936 10816 11864 [(1, 3773031, (.gap 0 true false)), (2, 6864006, (.gap 1 true false)), (6, 1428268, (.gap 5 true false))])
              (.dom2 7936 11168 12224 13 10 [3923312, 7001233, 1839993])
              .geom
              .geom
              (.prove 8100 11248 12100 [(1, 3737816, (.gap 0 false true)), (2, 6886985, (.gap 1 false true)), (6, 1374618, (.gap 5 false true))])
              (.dom2 8100 11608 12508 13 10 [3858720, 6998900, 1645064]))
            .geom
            .geom
            .geom
            .geom))
        (.split8
          (.split8
            .geom
            .geom
            .geom
            .geom
            .geom
            .geom
            (.dom1 7056 11648 13360 12 7 [4146243, 6760564, 3027683])
            (.dom1 7056 12320 14064 12 7 [4146243, 6760564, 3027683]))
          (.dom2 6400 12032 16128 12 9 [3938083, 6913680, 1814249])
          (.split8
            .geom
            .geom
            (.prove 7680 9728 11808 [(1, 3809523, (.gap 0 true false)), (2, 6791995, (.gap 1 true false)), (6, 1556153, (.gap 5 true false))])
            (.split8
              .geom
              .geom
              (.dom2 7936 10368 11416 13 9 [4096667, 6949176, 2317123])
              (.dom2 7936 10688 11744 13 9 [4068201, 6932799, 2221553])
              (.dom1 7680 11088 12144 13 8 [3976332, 6849436, 2939944])
              (.dom1 7680 11416 12480 13 8 [3976332, 6849436, 2939944])
              (.dom2 7936 10832 11888 13 9 [4031024, 6951808, 2119760])
              (.dom2 7936 11160 12224 13 9 [4001495, 6935787, 2021156]))
            (.split8
              .geom
              .geom
              (.dom1 7424 11136 12184 13 8 [4055409, 6825421, 2893598])
              (.dom1 7424 11472 12528 13 8 [4055409, 6825421, 2893598])
              (.dom1 7396 11840 12668 13 8 [4100970, 6797614, 2885434])
              (.dom1 7396 12184 13020 13 8 [4100970, 6797614, 2885434])
              (.dom1 7424 11584 12640 13 8 [4097192, 6832084, 2873564])
              (.dom1 7424 11928 12992 13 8 [4097192, 6832084, 2873564]))
            (.dom2 7168 11808 13952 12 9 [3908988, 6950706, 1743251])
            (.split8
              (.dom1 7680 10880 11928 13 8 [4020453, 6857805, 2875740])
              (.dom1 7680 11216 12272 13 8 [4020453, 6857805, 2875740])
              (.prove 7936 10624 11672 [(1, 3849297, (.gap 0 true false)), (2, 6849435, (.gap 1 true false)), (6, 1616629, (.gap 5 true false))])
              (.prove 7936 10960 12016 [(1, 3820643, (.gap 0 true false)), (2, 6849435, (.gap 1 true false)), (6, 1513250, (.gap 5 true false))])
              (.dom1 7680 11328 12384 13 8 [4062320, 6864007, 2809350])
              (.dom1 7680 11672 12736 13 8 [4062320, 6864007, 2809350])
              (.dom2 7936 11072 12128 13 10 [3958522, 6986340, 1928735])
              (.dom2 7936 11416 12480 12 9 [3928624, 6970311, 1823971]))
            (.dom2 7680 11296 13440 12 9 [3982157, 6959502, 1963063]))
          (.dom2 7168 11008 15360 13 9 [4079275, 6944337, 2237825])
          .geom
          .geom
          (.dom2 7744 11520 14400 13 10 [3950211, 6989476, 1867092])
          (.dom2 7744 12928 16384 11 9 [3812982, 6902038, 1438945])))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(1, 3444976, (.gap 0 true false)), (2, 6281975, (.gap 1 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (6, 2285298, (.gap 5 true false))])
          (.split8
            .geom
            .geom
            .geom
            .geom
            .geom
            (.prove 9216 5472 7424 [(1, 3482245, (.gap 0 true false)), (2, 6471091, (.gap 1 true false)), (6, 2728291, (.gap 5 true false))])
            .geom
            (.prove 9728 4960 6912 [(1, 3406162, (.gap 0 true false)), (2, 6366203, (.gap 1 true false)), (6, 2631578, (.gap 5 true false))]))
          (.prove 9216 4736 8704 [(1, 3295194, (.gap 0 true false)), (2, 6295012, (.gap 1 true false)), (6, 2631578, (.gap 5 true false))]))
        (.split8
          .geom
          .geom
          (.prove 9216 6912 8064 [(1, 3444976, (.gap 0 true false)), (2, 6608902, (.gap 1 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 9216 8064 9216 [(1, 3444976, (.gap 0 true false)), (2, 6654871, (.gap 1 true false)), (6, 2829181, (.gap 5 true false))])
          (.prove 8192 6912 11008 [(1, 3444976, (.gap 0 true false)), (2, 6608902, (.gap 1 true false)), (6, 1910582, (.gap 5 true false))])
          (.split8
            .geom
            .geom
            (.prove 8704 8064 10144 [(1, 3444976, (.gap 0 true false)), (2, 6699319, (.gap 1 true false)), (6, 2449627, (.gap 5 true false))])
            (.prove 8704 8640 10752 [(1, 3444976, (.gap 0 true false)), (2, 6704488, (.gap 1 true false)), (6, 2271228, (.gap 5 true false))])
            (.prove 8192 9536 11648 [(1, 3632019, (.gap 0 true false)), (2, 6809924, (.gap 1 true false)), (6, 1812108, (.gap 5 true false))])
            (.dom2 8192 10144 12288 14 9 [4195802, 6880716, 2587404])
            (.prove 8704 9024 11136 [(1, 3557636, (.gap 0 true false)), (2, 6778064, (.gap 1 true false)), (6, 2031392, (.gap 5 true false))])
            (.prove 8704 9632 11776 [(1, 3557636, (.gap 0 true false)), (2, 6769612, (.gap 1 true false)), (6, 1841686, (.gap 5 true false))]))
          (.prove 9216 5888 9984 [(1, 3295194, (.gap 0 true false)), (2, 6458358, (.gap 1 true false)), (6, 2356906, (.gap 5 true false))])
          (.prove 9216 7040 11264 [(1, 3295194, (.gap 0 true false)), (2, 6544296, (.gap 1 true false)), (6, 1976744, (.gap 5 true false))]))
        (.prove 10240 5120 7680 [(1, 3508771, (.gap 0 true false)), (2, 6373165, (.gap 1 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(1, 3508771, (.gap 0 true false)), (2, 6616805, (.gap 1 true false)), (6, 2246376, (.gap 5 true false))])
        (.split8
          (.prove 8192 6144 10112 [(1, 3661327, (.gap 0 true true)), (2, 6594360, (.gap 1 true true)), (6, 1903950, (.gap 5 true true))])
          (.split8
            (.prove 8192 7936 9952 [(1, 3736135, (.gap 0 true false)), (2, 6823027, (.gap 1 true false)), (6, 2185869, (.gap 5 true false))])
            (.prove 8192 8576 10624 [(1, 3736135, (.gap 0 true false)), (2, 6856390, (.gap 1 true false)), (6, 1985001, (.gap 5 true false))])
            (.prove 8704 7424 9440 [(1, 3661327, (.gap 0 true false)), (2, 6764293, (.gap 1 true false)), (6, 2412121, (.gap 5 true false))])
            (.prove 8704 8064 10112 [(1, 3661327, (.gap 0 true false)), (2, 6809131, (.gap 1 true false)), (6, 2211496, (.gap 5 true false))])
            (.prove 8192 8768 10816 [(1, 3831242, (.gap 0 true false)), (2, 6879721, (.gap 1 true false)), (6, 1797235, (.gap 5 true false))])
            (.prove 8192 9440 11520 [(1, 3824277, (.gap 0 true false)), (2, 6879721, (.gap 1 true false)), (6, 1583490, (.gap 5 true false))])
            (.prove 8704 8256 10304 [(1, 3756288, (.gap 0 true false)), (2, 6855386, (.gap 1 true false)), (6, 2028414, (.gap 5 true false))])
            (.prove 8704 8928 11008 [(1, 3756288, (.gap 0 true false)), (2, 6884253, (.gap 1 true false)), (6, 1813565, (.gap 5 true false))]))
          (.prove 9216 5120 9088 [(1, 3508771, (.gap 0 true false)), (2, 6400000, (.gap 1 true false)), (6, 2365131, (.gap 5 true false))])
          (.prove 9216 6400 10496 [(1, 3508771, (.gap 0 true false)), (2, 6597938, (.gap 1 true false)), (6, 1941987, (.gap 5 true false))])
          (.prove 8192 7680 10816 [(1, 3753178, (.gap 0 true true)), (2, 6815584, (.gap 1 true true)), (6, 1797235, (.gap 5 true true))])
          (.split8
            (.prove 8192 9600 11664 [(1, 3749461, (.gap 0 true true)), (2, 6893424, (.gap 1 true true)), (6, 1518560, (.gap 5 true true))])
            (.prove 8192 10304 12416 [(1, 3690631, (.gap 0 true true)), (2, 6893424, (.gap 1 true true)), (6, 1251793, (.gap 5 true true))])
            (.prove 8704 9088 11168 [(1, 3823906, (.gap 0 true false)), (2, 6924355, (.gap 1 true false)), (6, 1637178, (.gap 5 true false))])
            (.prove 8704 9792 11904 [(1, 3767065, (.gap 0 true false)), (2, 6937270, (.gap 1 true false)), (6, 1410197, (.gap 5 true false))])
            (.prove 8464 10432 11664 [(1, 3749461, (.gap 0 false true)), (2, 6923676, (.gap 1 false true)), (6, 1518560, (.gap 5 false true))])
            (.prove 8464 11168 12544 [(1, 3671518, (.gap 0 false true)), (2, 6923676, (.gap 1 false true)), (6, 1228070, (.gap 5 false true))])
            (.prove 8704 9920 11664 [(1, 3749461, (.gap 0 true true)), (2, 6945473, (.gap 1 true true)), (6, 1518560, (.gap 5 true true))])
            (.prove 8704 10656 12544 [(1, 3671518, (.gap 0 true true)), (2, 6945473, (.gap 1 true true)), (6, 1228070, (.gap 5 true true))]))
          (.prove 9216 6656 10752 [(1, 3689727, (.gap 0 true true)), (2, 6677367, (.gap 1 true true)), (6, 1807566, (.gap 5 true true))])
          (.split8
            (.prove 9216 8576 10656 [(1, 3766720, (.gap 0 true false)), (2, 6884469, (.gap 1 true false)), (6, 1869713, (.gap 5 true false))])
            (.prove 9216 9280 11392 [(1, 3766720, (.gap 0 true false)), (2, 6908444, (.gap 1 true false)), (6, 1641135, (.gap 5 true false))])
            (.prove 9728 8064 10144 [(1, 3689727, (.gap 0 true false)), (2, 6836368, (.gap 1 true false)), (6, 2100155, (.gap 5 true false))])
            (.prove 9728 8768 10880 [(1, 3689727, (.gap 0 true false)), (2, 6872048, (.gap 1 true false)), (6, 1870836, (.gap 5 true false))])
            (.prove 9216 9408 11520 [(1, 3771104, (.gap 0 true true)), (2, 6945239, (.gap 1 true true)), (6, 1543653, (.gap 5 true true))])
            (.prove 9216 10144 12288 [(1, 3709746, (.gap 0 true true)), (2, 6952854, (.gap 1 true true)), (6, 1275167, (.gap 5 true true))])
            (.prove 9728 8896 11008 [(1, 3768561, (.gap 0 true false)), (2, 6910343, (.gap 1 true false)), (6, 1710024, (.gap 5 true false))])
            (.prove 9728 9632 11776 [(1, 3768561, (.gap 0 true false)), (2, 6929057, (.gap 1 true false)), (6, 1468010, (.gap 5 true false))])))
        (.split8
          (.split8
            (.prove 8192 9216 11296 [(1, 3736135, (.gap 0 true false)), (2, 6857142, (.gap 1 true false)), (6, 1783398, (.gap 5 true false))])
            (.prove 8192 9856 11968 [(1, 3736135, (.gap 0 true false)), (2, 6857142, (.gap 1 true false)), (6, 1582528, (.gap 5 true false))])
            (.prove 8704 8704 10784 [(1, 3661327, (.gap 0 true false)), (2, 6833797, (.gap 1 true false)), (6, 2009083, (.gap 5 true false))])
            (.prove 8704 9344 11456 [(1, 3661327, (.gap 0 true false)), (2, 6840749, (.gap 1 true false)), (6, 1806527, (.gap 5 true false))])
            (.prove 8192 10112 12224 [(1, 3767847, (.gap 0 true false)), (2, 6879721, (.gap 1 true false)), (6, 1370825, (.gap 5 true false))])
            (.split8
              (.dom2 8192 11040 12104 13 9 [4001371, 6953361, 2030606])
              (.dom2 8192 11376 12448 12 9 [3970761, 6935878, 1928827])
              (.dom2 8448 10784 11848 13 9 [4037849, 6951414, 2140279])
              (.dom2 8448 11120 12192 13 9 [4007173, 6935726, 2038215])
              (.dom2 8192 11504 12576 12 9 [3934818, 6953155, 1830505])
              (.dom2 8192 11848 12928 12 9 [3903251, 6932845, 1726016])
              (.dom2 8448 11248 12320 12 9 [3971600, 6953894, 1941095])
              (.dom2 8448 11592 12672 12 9 [3939920, 6934924, 1836176]))
            (.prove 8704 9600 11712 [(1, 3756288, (.gap 0 true false)), (2, 6893557, (.gap 1 true false)), (6, 1598849, (.gap 5 true false))])
            (.prove 8704 10272 12416 [(1, 3756288, (.gap 0 true false)), (2, 6885868, (.gap 1 true false)), (6, 1385767, (.gap 5 true false))]))
          (.split8
            (.prove 8192 10496 12640 [(1, 3736135, (.gap 0 true false)), (2, 6851678, (.gap 1 true false)), (6, 1383584, (.gap 5 true false))])
            (.dom2 8192 11136 13312 12 8 [4061780, 6884925, 2185339])
            (.prove 8704 9984 12128 [(1, 3661327, (.gap 0 true false)), (2, 6832258, (.gap 1 true false)), (6, 1605177, (.gap 5 true false))])
            (.dom2 8704 10624 12800 12 8 [4131427, 6885672, 2394281])
            (.dom2 8192 11456 13632 12 9 [3990923, 6921365, 1976792])
            (.dom2 8192 12128 14336 11 8 [3924729, 6873264, 1774186])
            (.dom2 8704 10944 13120 13 9 [4062427, 6926311, 2191374])
            (.dom2 8704 11616 13824 12 8 [3995751, 6879527, 1987252]))
          (.split8
            (.prove 9216 8192 10272 [(1, 3585434, (.gap 0 true false)), (2, 6789250, (.gap 1 true false)), (6, 2232504, (.gap 5 true false))])
            (.prove 9216 8832 10944 [(1, 3585434, (.gap 0 true false)), (2, 6806020, (.gap 1 true false)), (6, 2028990, (.gap 5 true false))])
            (.prove 9728 7680 9760 [(1, 3508771, (.gap 0 true false)), (2, 6736842, (.gap 1 true false)), (6, 2452916, (.gap 5 true false))])
            (.prove 9728 8320 10432 [(1, 3508771, (.gap 0 true false)), (2, 6763974, (.gap 1 true false)), (6, 2249244, (.gap 5 true false))])
            (.prove 9216 9088 11200 [(1, 3680175, (.gap 0 true false)), (2, 6862188, (.gap 1 true false)), (6, 1825854, (.gap 5 true false))])
            (.prove 9216 9760 11904 [(1, 3680175, (.gap 0 true false)), (2, 6863751, (.gap 1 true false)), (6, 1610590, (.gap 5 true false))])
            (.prove 9728 8576 10688 [(1, 3603217, (.gap 0 true false)), (2, 6823385, (.gap 1 true false)), (6, 2051169, (.gap 5 true false))])
            (.prove 9728 9248 11392 [(1, 3603217, (.gap 0 true false)), (2, 6834784, (.gap 1 true false)), (6, 1834432, (.gap 5 true false))]))
          (.split8
            (.prove 9216 9472 11616 [(1, 3585434, (.gap 0 true false)), (2, 6806316, (.gap 1 true false)), (6, 1825862, (.gap 5 true false))])
            (.dom2 9216 10112 12288 14 9 [4200057, 6880846, 2600170])
            (.prove 9728 8960 11104 [(1, 3508771, (.gap 0 true false)), (2, 6773595, (.gap 1 true false)), (6, 2045034, (.gap 5 true false))])
            (.prove 9728 9600 11776 [(1, 3508771, (.gap 0 true false)), (2, 6767900, (.gap 1 true false)), (6, 1841686, (.gap 5 true false))])
            (.prove 9216 10432 12608 [(1, 3680175, (.gap 0 true false)), (2, 6849598, (.gap 1 true false)), (6, 1397449, (.gap 5 true false))])
            (.dom2 9216 11104 13312 12 8 [4066159, 6885391, 2198475])
            (.prove 9728 9920 12096 [(1, 3603217, (.gap 0 true false)), (2, 6829378, (.gap 1 true false)), (6, 1619003, (.gap 5 true false))])
            (.dom2 9728 10592 12800 12 8 [4135749, 6885975, 2407246]))
          (.split8
            (.split8
              (.dom2 8192 11264 12328 13 10 [3930611, 6986512, 1844629])
              (.dom2 8192 11616 12688 12 9 [3899615, 6969013, 1736662])
              (.prove 8448 11008 12072 [(1, 3790301, (.gap 0 true false)), (2, 6920376, (.gap 1 true false)), (6, 1438588, (.gap 5 true false))])
              (.dom2 8448 11360 12432 12 9 [3936733, 6970555, 1848376])
              (.dom2 8192 11712 12784 12 9 [3865201, 6983557, 1647518])
              (.dom2 8192 12072 13152 11 9 [3833241, 6966455, 1536899])
              (.dom2 8448 11456 12528 13 10 [3902622, 6985813, 1760286])
              (.dom2 8448 11816 12896 12 9 [3870538, 6967517, 1649150]))
            (.dom2 8192 11712 13888 12 9 [3922746, 6952368, 1784582])
            (.prove 8704 10496 12640 [(1, 3706350, (.gap 0 true false)), (2, 6931407, (.gap 1 true false)), (6, 1185235, (.gap 5 true false))])
            (.split8
              (.dom2 8704 11456 12536 12 9 [3941725, 6953431, 1851272])
              (.dom2 8704 11808 12896 12 9 [3908988, 6932951, 1743251])
              (.dom2 8960 11200 12280 12 9 [3978480, 6953924, 1961780])
              (.dom2 8960 11552 12640 12 9 [3945639, 6935204, 1853356])
              (.dom2 8704 11920 13008 12 9 [3874782, 6950513, 1649998])
              (.dom2 8704 12280 13376 11 9 [3841152, 6930553, 1539461])
              (.dom2 8960 11664 12752 12 9 [3911762, 6951995, 1761182])
              (.dom2 8960 12024 13120 12 9 [3877980, 6932389, 1650097]))
            (.dom2 8464 11904 13456 12 9 [3857726, 6982995, 1610591])
            (.dom2 8464 12640 14400 11 9 [3789266, 6942894, 1383585])
            (.dom2 8704 11392 13456 13 10 [3932100, 6989843, 1834433])
            (.dom2 8704 12128 14336 12 9 [3863028, 6949432, 1605178]))
          (.dom2 8192 11904 16384 12 9 [3955864, 6914007, 1867591])
          (.split8
            (.prove 9216 9984 12128 [(1, 3766720, (.gap 0 true false)), (2, 6912370, (.gap 1 true false)), (6, 1413628, (.gap 5 true false))])
            (.split8
              (.dom2 9216 10944 12024 13 9 [4015073, 6952958, 2071801])
              (.dom2 9216 11296 12384 12 9 [3982157, 6936074, 1963063])
              (.dom2 9472 10688 11768 13 9 [4051475, 6950708, 2181249])
              (.dom2 9472 11040 12128 13 9 [4018517, 6935518, 2072293])
              (.dom2 9216 11408 12496 12 9 [3948628, 6953665, 1872026])
              (.dom2 9216 11768 12864 12 9 [3914722, 6933397, 1760477])
              (.dom2 9472 11152 12240 12 9 [3985355, 6953911, 1982449])
              (.dom2 9472 11512 12608 12 9 [3951354, 6935459, 1870526]))
            (.prove 9728 9472 11616 [(1, 3689727, (.gap 0 true false)), (2, 6886397, (.gap 1 true false)), (6, 1641510, (.gap 5 true false))])
            (.prove 9728 10176 12352 [(1, 3689727, (.gap 0 true false)), (2, 6882230, (.gap 1 true false)), (6, 1413903, (.gap 5 true false))])
            (.split8
              (.dom2 9216 11136 12216 13 10 [3949228, 6986640, 1900729])
              (.dom2 9216 11504 12592 12 9 [3915869, 6969908, 1785583])
              (.prove 9472 10880 11960 [(1, 3806836, (.gap 0 true false)), (2, 6958612, (.gap 1 true false)), (6, 1488488, (.gap 5 true false))])
              (.dom2 9472 11248 12336 12 9 [3952930, 6970867, 1897126])
              (.dom2 9216 11584 12672 12 9 [3883925, 6984890, 1703942])
              (.dom2 9216 11960 13056 12 9 [3849568, 6967097, 1586037])
              (.dom2 9472 11328 12416 13 10 [3921290, 6986472, 1816539])
              (.dom2 9472 11704 12800 12 9 [3886828, 6968169, 1698180]))
            (.dom2 9216 11616 13824 12 9 [3936487, 6954416, 1825863])
            (.prove 9728 10368 12544 [(1, 3720543, (.gap 0 true false)), (2, 6927282, (.gap 1 true false)), (6, 1228070, (.gap 5 true false))])
            (.split8
              (.dom2 9728 11360 12456 12 9 [3955526, 6953858, 1892765])
              (.dom2 9728 11728 12832 12 9 [3920454, 6933816, 1777696])
              (.dom2 9984 11104 12200 13 9 [3992223, 6953855, 2003100])
              (.dom2 9984 11472 12576 12 9 [3957066, 6935686, 1887686])
              (.dom2 9728 11824 12928 12 9 [3888661, 6950696, 1691727])
              (.dom2 9728 12200 13312 12 9 [3852669, 6931274, 1574058])
              (.dom2 9984 11568 12672 12 9 [3925601, 6952823, 1802793])
              (.dom2 9984 11944 13056 12 9 [3889472, 6932679, 1684622])))
          (.dom2 9216 10880 15360 13 9 [4096717, 6949054, 2290151]))
        (.split8
          (.split8
            .geom
            (.prove 10240 5248 7232 [(1, 3431635, (.gap 0 true false)), (2, 6426370, (.gap 1 true false)), (6, 2423924, (.gap 5 true false))])
            .geom
            .geom
            .geom
            (.prove 10240 6048 8064 [(1, 3525708, (.gap 0 true false)), (2, 6577748, (.gap 1 true false)), (6, 2314007, (.gap 5 true false))])
            .geom
            (.prove 10752 5536 7552 [(1, 3447922, (.gap 0 true false)), (2, 6483534, (.gap 1 true false)), (6, 2208835, (.gap 5 true false))]))
          (.prove 10240 5376 9472 [(1, 3354297, (.gap 0 true false)), (2, 6422520, (.gap 1 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(1, 3534136, (.gap 0 true false)), (2, 6501922, (.gap 1 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(1, 3534136, (.gap 0 true false)), (2, 6689825, (.gap 1 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(1, 3534136, (.gap 0 true false)), (2, 6501922, (.gap 1 true false)), (6, 1976967, (.gap 5 true false))])
          (.split8
            (.prove 10240 7552 9632 [(1, 3612108, (.gap 0 true false)), (2, 6779790, (.gap 1 true false)), (6, 2196589, (.gap 5 true false))])
            (.prove 10240 8256 10368 [(1, 3612108, (.gap 0 true false)), (2, 6827801, (.gap 1 true false)), (6, 2098587, (.gap 5 true false))])
            (.prove 10752 7040 9120 [(1, 3534136, (.gap 0 true false)), (2, 6714510, (.gap 1 true false)), (6, 2096219, (.gap 5 true false))])
            (.prove 10752 7744 9856 [(1, 3534136, (.gap 0 true false)), (2, 6775448, (.gap 1 true false)), (6, 2096219, (.gap 5 true false))])
            (.prove 10240 8384 10496 [(1, 3691073, (.gap 0 true false)), (2, 6867409, (.gap 1 true false)), (6, 1941987, (.gap 5 true false))])
            (.prove 10240 9120 11264 [(1, 3691073, (.gap 0 true false)), (2, 6897897, (.gap 1 true false)), (6, 1698703, (.gap 5 true false))])
            (.prove 10752 7872 9984 [(1, 3613156, (.gap 0 true false)), (2, 6816157, (.gap 1 true false)), (6, 1976967, (.gap 5 true false))])
            (.prove 10752 8608 10752 [(1, 3613156, (.gap 0 true false)), (2, 6859077, (.gap 1 true false)), (6, 1927985, (.gap 5 true false))]))
          (.split8
            .geom
            (.prove 11264 5824 7872 [(1, 3456062, (.gap 0 true false)), (2, 6537696, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            .geom
            (.prove 11776 6624 7360 [(1, 3535062, (.gap 0 true false)), (2, 6672454, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            .geom
            (.prove 11264 6624 8704 [(1, 3535062, (.gap 0 true false)), (2, 6672454, (.gap 1 true false)), (6, 1874119, (.gap 5 true false))])
            .geom
            (.split8
              .geom
              (.prove 11776 6736 7776 [(1, 3496021, (.gap 0 true false)), (2, 6689492, (.gap 1 true false)), (6, 1876908, (.gap 5 true false))])
              .geom
              (.dom1 12032 7144 7520 11 11 [3533005, 7066009, 1876909])
              (.prove 11776 6768 7808 [(1, 3533004, (.gap 0 true false)), (2, 6700972, (.gap 1 true false)), (6, 1820188, (.gap 5 true false))])
              (.prove 11776 7144 8192 [(1, 3533004, (.gap 0 true false)), (2, 6747806, (.gap 1 true false)), (6, 1820188, (.gap 5 true false))])
              (.prove 12032 6512 7552 [(1, 3494017, (.gap 0 true false)), (2, 6661159, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))])
              (.prove 12032 6888 7936 [(1, 3494017, (.gap 0 true false)), (2, 6711903, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))])))
          (.split8
            (.prove 11264 6528 8608 [(1, 3456062, (.gap 0 true false)), (2, 6640347, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11264 7232 9344 [(1, 3456062, (.gap 0 true false)), (2, 6714767, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11776 7360 8096 [(1, 3535062, (.gap 0 true false)), (2, 6756340, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11776 8096 8832 [(1, 3535062, (.gap 0 true false)), (2, 6812322, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11264 7360 9472 [(1, 3535062, (.gap 0 true false)), (2, 6756340, (.gap 1 true false)), (6, 1874119, (.gap 5 true false))])
            (.prove 11264 8096 10240 [(1, 3535062, (.gap 0 true false)), (2, 6812322, (.gap 1 true false)), (6, 1874119, (.gap 5 true false))])
            (.prove 11776 6848 8960 [(1, 3457022, (.gap 0 true false)), (2, 6687749, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))])
            (.prove 11776 7584 9728 [(1, 3457022, (.gap 0 true false)), (2, 6757389, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))])))
        (.split8
          (.prove 10240 6656 10880 [(1, 3354297, (.gap 0 true false)), (2, 6574295, (.gap 1 true false)), (6, 1966918, (.gap 5 true false))])
          (.split8
            (.prove 10240 8448 10592 [(1, 3431635, (.gap 0 true false)), (2, 6733857, (.gap 1 true false)), (6, 2262047, (.gap 5 true false))])
            (.prove 10240 9088 11264 [(1, 3431635, (.gap 0 true false)), (2, 6737020, (.gap 1 true false)), (6, 2057513, (.gap 5 true false))])
            (.prove 10752 9408 10080 [(1, 3525708, (.gap 0 true false)), (2, 6802602, (.gap 1 true false)), (6, 2423924, (.gap 5 true false))])
            (.dom2 10752 10080 10752 13 8 [4204307, 6859028, 2612921])
            (.prove 10240 9408 11584 [(1, 3525708, (.gap 0 true false)), (2, 6802602, (.gap 1 true false)), (6, 1839612, (.gap 5 true false))])
            (.prove 10240 10080 12288 [(1, 3525708, (.gap 0 true false)), (2, 6790941, (.gap 1 true false)), (6, 1624365, (.gap 5 true false))])
            (.prove 10752 8896 11072 [(1, 3447922, (.gap 0 true false)), (2, 6769016, (.gap 1 true false)), (6, 2058667, (.gap 5 true false))])
            (.prove 10752 9568 11776 [(1, 3447922, (.gap 0 true false)), (2, 6766163, (.gap 1 true false)), (6, 1841686, (.gap 5 true false))]))
          (.prove 11264 8448 9856 [(1, 3534136, (.gap 0 true false)), (2, 6775184, (.gap 1 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 9856 11264 [(1, 3534136, (.gap 0 true false)), (2, 6780887, (.gap 1 true false)), (6, 1976744, (.gap 5 true false))])
          (.split8
            (.prove 10240 8960 11104 [(1, 3612108, (.gap 0 true false)), (2, 6853195, (.gap 1 true false)), (6, 1868250, (.gap 5 true false))])
            (.prove 10240 9664 11840 [(1, 3612108, (.gap 0 true false)), (2, 6858850, (.gap 1 true false)), (6, 1638636, (.gap 5 true false))])
            (.prove 10752 8448 10592 [(1, 3534136, (.gap 0 true false)), (2, 6812492, (.gap 1 true false)), (6, 2093171, (.gap 5 true false))])
            (.prove 10752 9152 11328 [(1, 3534136, (.gap 0 true false)), (2, 6828568, (.gap 1 true false)), (6, 1862312, (.gap 5 true false))])
            (.prove 10240 9856 12032 [(1, 3691073, (.gap 0 true false)), (2, 6906539, (.gap 1 true false)), (6, 1456413, (.gap 5 true false))])
            (.split8
              (.dom2 10240 10848 11944 13 9 [4028748, 6952379, 2112916])
              (.dom2 10240 11216 12320 13 9 [3993538, 6936159, 1997253])
              (.dom2 10496 10592 11688 13 9 [4065072, 6950605, 2222127])
              (.dom2 10496 10960 12064 13 9 [4029842, 6935196, 2106317])
              (.dom2 10240 11312 12416 12 9 [3962418, 6954009, 1913488])
              (.dom2 10240 11688 12800 12 9 [3926183, 6934209, 1794907])
              (.dom2 10496 11056 12160 13 9 [3999085, 6953757, 2023732])
              (.dom2 10496 11432 12544 12 9 [3962775, 6935885, 1904835]))
            (.prove 10752 9344 11520 [(1, 3613156, (.gap 0 true false)), (2, 6878785, (.gap 1 true false)), (6, 1684130, (.gap 5 true false))])
            (.prove 10752 10080 12288 [(1, 3613156, (.gap 0 true false)), (2, 6878359, (.gap 1 true false)), (6, 1442031, (.gap 5 true false))]))
          (.split8
            (.prove 10240 10368 12576 [(1, 3612108, (.gap 0 true false)), (2, 6847420, (.gap 1 true false)), (6, 1411313, (.gap 5 true false))])
            (.dom2 10240 11072 13312 12 8 [4070534, 6885858, 2211602])
            (.prove 10752 9856 12064 [(1, 3534136, (.gap 0 true false)), (2, 6826394, (.gap 1 true false)), (6, 1632825, (.gap 5 true false))])
            (.dom2 10752 10560 12800 14 9 [4140066, 6886279, 2420198])
            (.dom2 10240 11328 13568 13 9 [4008866, 6923441, 2030638])
            (.dom2 10240 12064 14336 11 8 [3933634, 6873498, 1800900])
            (.dom2 10752 10816 13056 13 9 [4080180, 6927392, 2244652])
            (.dom2 10752 11552 13824 12 8 [4004589, 6880768, 2013767]))
          (.split8
            (.prove 11264 7936 10080 [(1, 3456062, (.gap 0 true false)), (2, 6764042, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11264 8640 10816 [(1, 3456062, (.gap 0 true false)), (2, 6791123, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11776 8832 9568 [(1, 3535062, (.gap 0 true false)), (2, 6843732, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11776 9568 10304 [(1, 3535062, (.gap 0 true false)), (2, 6853706, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.prove 11264 8832 11008 [(1, 3535062, (.gap 0 true false)), (2, 6843732, (.gap 1 true false)), (6, 1874119, (.gap 5 true false))])
            (.prove 11264 9568 11776 [(1, 3535062, (.gap 0 true false)), (2, 6853706, (.gap 1 true false)), (6, 1666666, (.gap 5 true false))])
            (.prove 11776 8320 10496 [(1, 3457022, (.gap 0 true false)), (2, 6801115, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))])
            (.prove 11776 9056 11264 [(1, 3457022, (.gap 0 true false)), (2, 6822100, (.gap 1 true false)), (6, 1764705, (.gap 5 true false))]))
          (.split8
            (.prove 11264 9344 11552 [(1, 3456062, (.gap 0 true false)), (2, 6798781, (.gap 1 true false)), (6, 1853355, (.gap 5 true false))])
            (.prove 11264 10048 12288 [(1, 3456062, (.gap 0 true false)), (2, 6789578, (.gap 1 true false)), (6, 1624365, (.gap 5 true false))])
            (.prove 11776 10304 11040 [(1, 3535062, (.gap 0 true false)), (2, 6845143, (.gap 1 true false)), (6, 1988472, (.gap 5 true false))])
            (.dom2 11776 11040 11776 12 8 [4074906, 6873509, 2224718])
            (.prove 11264 10304 12544 [(1, 3535062, (.gap 0 true false)), (2, 6845143, (.gap 1 true false)), (6, 1425175, (.gap 5 true false))])
            (.dom2 11264 11040 13312 12 8 [4074906, 6886325, 2224718])
            (.prove 11776 9792 12032 [(1, 3457022, (.gap 0 true false)), (2, 6823308, (.gap 1 true false)), (6, 1646643, (.gap 5 true false))])
            (.dom2 11776 10528 12800 14 9 [4144380, 6886583, 2433138]))))
      .geom
      (.dom1 12288 6144 12288 11 11 [3529412, 7058824, 1764706])
      .geom
      (.split8
        (.split8
          (.prove 9216 9216 10816 [(1, 3753178, (.gap 0 false true)), (2, 6956521, (.gap 1 false true)), (6, 1797235, (.gap 5 false true))])
          (.prove 9216 10752 12544 [(1, 3616998, (.gap 0 false true)), (2, 6956521, (.gap 1 false true)), (6, 1228070, (.gap 5 false true))])
          (.prove 9216 8192 10816 [(1, 3753178, (.gap 0 true true)), (2, 6871165, (.gap 1 true true)), (6, 1797235, (.gap 5 true true))])
          (.prove 9216 9728 12544 [(1, 3616998, (.gap 0 true true)), (2, 6934071, (.gap 1 true true)), (6, 1228070, (.gap 5 true true))])
          .geom
          .geom
          .geom
          .geom)
        (.split8
          (.dom2 9216 12288 14400 11 9 [3840001, 6979866, 1536001])
          (.dom2 9216 13824 16384 11 8 [3687433, 6875236, 1062298])
          (.split8
            (.dom2 9216 11776 13456 12 9 [3876358, 6983312, 1666667])
            (.dom2 9216 12544 14400 11 9 [3803110, 6944529, 1425176])
            (.dom2 9728 11264 13456 13 10 [3950618, 6992326, 1890167])
            (.dom2 9728 12032 14272 12 9 [3876830, 6950047, 1646644])
            .geom
            .geom
            (.dom2 10000 12160 13456 11 9 [3820404, 6981267, 1498264])
            (.dom2 10000 12960 14400 11 9 [3743095, 6936123, 1244881]))
          (.dom2 9216 12800 16384 11 9 [3830902, 6904669, 1492705])
          .geom
          .geom
          .geom
          .geom)
        (.split8
          (.prove 10240 7168 10816 [(1, 3685220, (.gap 0 true true)), (2, 6751054, (.gap 1 true true)), (6, 1721611, (.gap 5 true true))])
          (.split8
            (.prove 10240 9216 11360 [(1, 3762861, (.gap 0 true true)), (2, 6933076, (.gap 1 true true)), (6, 1570913, (.gap 5 true true))])
            (.prove 10240 9984 12160 [(1, 3728859, (.gap 0 true true)), (2, 6946189, (.gap 1 true true)), (6, 1298184, (.gap 5 true true))])
            (.prove 10752 8704 10848 [(1, 3685220, (.gap 0 true false)), (2, 6895200, (.gap 1 true false)), (6, 1782716, (.gap 5 true false))])
            (.prove 10752 9472 11648 [(1, 3685220, (.gap 0 true false)), (2, 6920125, (.gap 1 true false)), (6, 1525778, (.gap 5 true false))])
            (.prove 10240 10048 11664 [(1, 3749461, (.gap 0 true true)), (2, 6978025, (.gap 1 true true)), (6, 1518560, (.gap 5 true true))])
            (.prove 10240 10848 12544 [(1, 3671518, (.gap 0 true true)), (2, 6974136, (.gap 1 true true)), (6, 1228070, (.gap 5 true true))])
            (.prove 10752 9536 11664 [(1, 3749461, (.gap 0 true true)), (2, 6952743, (.gap 1 true true)), (6, 1518560, (.gap 5 true true))])
            (.prove 10752 10336 12544 [(1, 3671518, (.gap 0 true true)), (2, 6959943, (.gap 1 true true)), (6, 1228070, (.gap 5 true true))]))
          (.split8
            (.prove 11264 6656 8736 [(1, 3607327, (.gap 0 true false)), (2, 6688668, (.gap 1 true false)), (6, 1753902, (.gap 5 true false))])
            (.prove 11264 7424 9536 [(1, 3607327, (.gap 0 true false)), (2, 6784452, (.gap 1 true false)), (6, 1753902, (.gap 5 true false))])
            (.split8
              .geom
              .geom
              .geom
              .geom
              .geom
              (.dom1 11776 7176 8224 12 11 [3673095, 7059097, 1814699])
              .geom
              .geom)
            (.prove 11776 6912 9024 [(1, 3529411, (.gap 0 true false)), (2, 6715367, (.gap 1 true false)), (6, 1649438, (.gap 5 true false))])
            (.prove 11264 7424 9536 [(1, 3673094, (.gap 0 true false)), (2, 6798440, (.gap 1 true false)), (6, 1628532, (.gap 5 true false))])
            (.prove 11264 8224 10368 [(1, 3673094, (.gap 0 true false)), (2, 6874347, (.gap 1 true false)), (6, 1628532, (.gap 5 true false))])
            (.split8
              .geom
              (.prove 11776 7568 8624 [(1, 3634298, (.gap 0 true false)), (2, 6816653, (.gap 1 true false)), (6, 1641589, (.gap 5 true false))])
              .geom
              (.dom1 12032 7312 8368 12 11 [3664945, 7050540, 1702442])
              .geom
              (.prove 11776 7960 9024 [(1, 3664944, (.gap 0 true false)), (2, 6862518, (.gap 1 true false)), (6, 1579531, (.gap 5 true false))])
              .geom
              (.prove 12032 7704 8768 [(1, 3626263, (.gap 0 true false)), (2, 6833178, (.gap 1 true false)), (6, 1528998, (.gap 5 true false))]))
            (.prove 11776 7712 9856 [(1, 3595505, (.gap 0 true false)), (2, 6819317, (.gap 1 true false)), (6, 1528998, (.gap 5 true false))]))
          (.split8
            (.prove 11264 8192 10336 [(1, 3607327, (.gap 0 true false)), (2, 6849178, (.gap 1 true false)), (6, 1753902, (.gap 5 true false))])
            (.prove 11264 8960 11136 [(1, 3607327, (.gap 0 true false)), (2, 6886602, (.gap 1 true false)), (6, 1753902, (.gap 5 true false))])
            (.prove 11776 7680 9824 [(1, 3529411, (.gap 0 true false)), (2, 6794742, (.gap 1 true false)), (6, 1649438, (.gap 5 true false))])
            (.prove 11776 8448 10624 [(1, 3529411, (.gap 0 true false)), (2, 6845331, (.gap 1 true false)), (6, 1649438, (.gap 5 true false))])
            (.prove 11264 9024 11200 [(1, 3673094, (.gap 0 true false)), (2, 6919809, (.gap 1 true false)), (6, 1622592, (.gap 5 true false))])
            (.prove 11264 9824 12032 [(1, 3673094, (.gap 0 true false)), (2, 6938827, (.gap 1 true false)), (6, 1352347, (.gap 5 true false))])
            (.prove 11776 8512 10688 [(1, 3595505, (.gap 0 true false)), (2, 6878912, (.gap 1 true false)), (6, 1528998, (.gap 5 true false))])
            (.prove 11776 9312 11520 [(1, 3595505, (.gap 0 true false)), (2, 6910465, (.gap 1 true false)), (6, 1528998, (.gap 5 true false))]))
          (.prove 10816 8704 10816 [(1, 3753178, (.gap 0 false true)), (2, 6918049, (.gap 1 false true)), (6, 1593406, (.gap 5 false true))])
          (.prove 10816 10368 12544 [(1, 3616998, (.gap 0 false true)), (2, 6961030, (.gap 1 false true)), (6, 1228070, (.gap 5 false true))])
          (.split8
            (.prove 11264 8192 10000 [(1, 3732615, (.gap 0 true true)), (2, 6887139, (.gap 1 true true)), (6, 1498685, (.gap 5 true true))])
            (.prove 11264 9024 10816 [(1, 3732615, (.gap 0 true true)), (2, 6943060, (.gap 1 true true)), (6, 1498685, (.gap 5 true true))])
            (.dom1 11776 7680 9824 12 10 [3786153, 7034545, 1628533])
            (.dom1 11776 8512 10688 12 10 [3786153, 7034545, 1628533])
            (.prove 11664 8960 10000 [(1, 3786152, (.gap 0 false true)), (2, 6955632, (.gap 1 false true)), (6, 1468010, (.gap 5 false true))])
            (.prove 11664 9824 10816 [(1, 3786152, (.gap 0 false true)), (2, 6983284, (.gap 1 false true)), (6, 1468010, (.gap 5 false true))])
            (.dom1 11776 8448 10000 12 10 [3833976, 7011394, 1570390])
            (.dom1 11776 9312 10816 12 10 [3833976, 7011394, 1570390]))
          (.prove 11264 9344 12544 [(1, 3616998, (.gap 0 true true)), (2, 6912455, (.gap 1 true true)), (6, 1228070, (.gap 5 true true))]))
        (.split8
          (.split8
            (.split8
              (.prove 10240 11008 12104 [(1, 3785575, (.gap 0 true false)), (2, 6961061, (.gap 1 true false)), (6, 1424326, (.gap 5 true false))])
              (.dom2 10240 11392 12496 12 9 [3932100, 6970570, 1834433])
              (.prove 10496 10752 11848 [(1, 3762861, (.gap 0 true false)), (2, 6955758, (.gap 1 true false)), (6, 1538353, (.gap 5 true false))])
              (.dom2 10496 11136 12240 12 9 [3969099, 6970938, 1945789])
              (.dom2 10240 11456 12560 13 10 [3902622, 6985911, 1760286])
              (.dom2 10240 11848 12960 12 9 [3865880, 6967463, 1635132])
              (.dom2 10496 11200 12304 13 10 [3939924, 6986809, 1872693])
              (.dom2 10496 11592 12704 12 9 [3903100, 6969290, 1747151]))
            (.dom2 10240 11520 13760 12 9 [3950211, 6956346, 1867092])
            (.prove 10752 10240 12448 [(1, 3685220, (.gap 0 true false)), (2, 6922737, (.gap 1 true false)), (6, 1270904, (.gap 5 true false))])
            (.split8
              (.dom2 10752 11264 12376 12 9 [3969306, 6954119, 1934196])
              (.dom2 10752 11648 12768 12 9 [3931909, 6934576, 1812109])
              (.dom2 11008 11008 12120 13 9 [4005942, 6953615, 2044346])
              (.dom2 11008 11392 12512 12 9 [3968480, 6936058, 1921974])
              (.dom2 10752 11728 12848 12 9 [3902526, 6951379, 1733415])
              (.dom2 10752 12120 13248 12 9 [3864178, 6931862, 1608635])
              (.dom2 11008 11472 12592 12 9 [3939423, 6953488, 1844351])
              (.dom2 11008 11864 12992 12 9 [3900956, 6932831, 1719120]))
            (.dom2 10240 11648 13456 12 9 [3894967, 6984917, 1722673])
            (.dom2 10240 12448 14400 11 9 [3816950, 6945978, 1466752])
            (.split8
              (.dom2 10752 11392 12504 13 10 [3911960, 6986303, 1788424])
              (.dom2 10752 11792 12912 12 9 [3874030, 6967542, 1659661])
              (.dom2 11008 11136 12248 13 10 [3949228, 6986856, 1900729])
              (.dom2 11008 11536 12656 12 9 [3911227, 6969765, 1771612])
              (.dom2 10752 11840 12960 12 9 [3846453, 6983200, 1591025])
              (.dom2 10752 12248 13376 11 9 [3807561, 6964899, 1459609])
              (.dom2 11008 11584 12704 12 9 [3883925, 6984942, 1703942])
              (.dom2 11008 11992 13120 12 9 [3844905, 6966942, 1572002]))
            (.dom2 10752 11936 14208 12 9 [3890621, 6950463, 1688073]))
          (.dom2 10240 11776 16384 12 9 [3973613, 6917294, 1920839])
          (.split8
            (.prove 11264 9728 11936 [(1, 3607327, (.gap 0 true false)), (2, 6900269, (.gap 1 true false)), (6, 1499176, (.gap 5 true false))])
            (.split8
              (.dom2 11264 10752 11864 13 9 [4042394, 6951623, 2153945])
              (.dom2 11264 11136 12256 13 9 [4004902, 6936132, 2031393])
              (.dom2 11520 10496 11608 13 9 [4078635, 6950359, 2262908])
              (.dom2 11520 10880 12000 13 9 [4041149, 6934759, 2140283])
              (.dom2 11264 11216 12336 12 9 [3976188, 6954186, 1954887])
              (.dom2 11264 11608 12736 12 9 [3937632, 6934917, 1829301])
              (.dom2 11520 10960 12080 13 9 [4012791, 6953429, 2064940])
              (.dom2 11520 11352 12480 12 9 [3974182, 6936203, 1939103]))
            (.prove 11776 9216 11424 [(1, 3529411, (.gap 0 true false)), (2, 6870717, (.gap 1 true false)), (6, 1649438, (.gap 5 true false))])
            (.prove 11776 9984 12224 [(1, 3529411, (.gap 0 true false)), (2, 6874254, (.gap 1 true false)), (6, 1470152, (.gap 5 true false))])
            (.split8
              (.prove 11264 10880 11992 [(1, 3711866, (.gap 0 true false)), (2, 6958612, (.gap 1 true false)), (6, 1474234, (.gap 5 true false))])
              (.dom2 11264 11280 12400 12 9 [3948305, 6970996, 1883206])
              (.prove 11520 10624 11736 [(1, 3673094, (.gap 0 true false)), (2, 6952493, (.gap 1 true false)), (6, 1588178, (.gap 5 true false))])
              (.dom2 11520 11024 12144 12 9 [3985237, 6970767, 1994359])
              (.dom2 11264 11328 12448 13 10 [3921290, 6986616, 1816539])
              (.dom2 11264 11736 12864 12 9 [3882176, 6967816, 1684177])
              (.dom2 11520 11072 12192 13 10 [3958522, 6986820, 1928735])
              (.dom2 11520 11480 12608 12 9 [3919349, 6970181, 1796057]))
            (.dom2 11264 11424 13696 12 9 [3963916, 6958156, 1908264])
            (.prove 11776 10112 12352 [(1, 3595505, (.gap 0 true false)), (2, 6917768, (.gap 1 true false)), (6, 1313733, (.gap 5 true false))])
            (.split8
              (.dom2 11776 11168 12296 12 9 [3983064, 6954210, 1975561])
              (.dom2 11776 11568 12704 12 9 [3943352, 6935230, 1846485])
              (.dom1 12032 10912 12040 12 11 [3664945, 7050540, 1702442])
              (.dom1 12032 11312 12448 12 11 [3664945, 7050540, 1702442])
              (.dom2 11776 11632 12768 12 9 [3916377, 6952359, 1775058])
              (.dom2 11776 12040 13184 12 9 [3875681, 6932315, 1643189])
              (.dom2 12032 11376 12512 12 9 [3953227, 6953989, 1885854])
              (.dom2 12032 11784 12928 12 9 [3912429, 6933239, 1753588])))
          (.split8
            (.dom2 11264 11264 13536 13 9 [4017821, 6924421, 2057514])
            (.dom2 11264 12032 14336 11 8 [3938083, 6873584, 1814249])
            (.dom2 11776 10752 13024 13 9 [4089036, 6927869, 2271229])
            (.dom2 11776 11520 13824 12 8 [4009005, 6881389, 2027014])
            (.dom2 11264 12224 14528 12 9 [3882560, 6912547, 1651593])
            (.dom2 11264 13024 15360 11 8 [3799536, 6861530, 1398606])
            (.dom2 11776 11712 14016 12 9 [3954925, 6917097, 1868759])
            (.dom2 11776 12512 14848 11 8 [3871176, 6870134, 1613527]))
          (.dom2 10816 12032 14400 12 9 [3876830, 6982312, 1646644])
          (.dom2 10816 13696 16384 11 8 [3705363, 6879929, 1116087])
          (.split8
            (.dom2 11264 11520 13456 13 10 [3913548, 6987373, 1778598])
            (.dom2 11264 12352 14400 11 9 [3830783, 6947239, 1508309])
            (.dom1 11776 11008 13280 12 10 [3786153, 7034545, 1628533])
            (.dom1 11776 11840 14144 12 10 [3786153, 7034545, 1628533])
            (.dom2 11664 12416 13456 11 9 [3783027, 6978116, 1385768])
            (.dom2 11664 13280 14400 11 9 [3696924, 6927386, 1106174])
            (.dom1 11776 11904 13456 12 10 [3833976, 7011394, 1570390])
            (.dom1 11776 12768 14400 12 10 [3833976, 7011394, 1570390]))
          (.dom2 11264 12672 16384 12 9 [3848811, 6906986, 1546431]))
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.split8
        (.split8
          (.dom1 12288 5120 9344 12 11 [3655537, 7058824, 1764706])
          (.dom1 12288 6656 11008 12 11 [3655537, 7058824, 1764706])
          (.dom1 13312 6656 8320 10 10 [3501684, 7003368, 1313132])
          (.dom1 13312 8320 9984 10 10 [3501684, 7003368, 1313132])
          (.dom1 12288 6656 10816 12 10 [3758390, 7029877, 1528999])
          (.dom1 12288 8320 12544 12 10 [3758390, 7029877, 1528999])
          (.dom1 13312 5632 9984 11 10 [3607086, 7003368, 1313132])
          (.dom1 13312 7296 11776 11 10 [3607086, 7003368, 1313132]))
        (.split8
          (.dom1 12288 8192 12672 12 11 [3655537, 7058824, 1764706])
          (.dom1 12288 9728 14336 12 11 [3655537, 7058824, 1764706])
          (.dom1 13312 9984 11648 10 10 [3501684, 7003368, 1313132])
          (.dom1 13312 11648 13312 10 10 [3501684, 7003368, 1313132])
          (.dom1 12288 9984 14400 12 10 [3758390, 7029877, 1528999])
          (.dom1 12288 11648 16384 12 10 [3758390, 7029877, 1528999])
          (.dom1 13312 8960 13568 11 10 [3607086, 7003368, 1313132])
          (.dom1 13312 10624 15360 11 10 [3607086, 7003368, 1313132]))
        (.dom1 14336 7168 10752 10 9 [3456791, 6913581, 864198])
        (.dom1 14336 10752 14336 10 9 [3456791, 6913581, 864198])
        (.dom1 12544 7168 12544 12 9 [3866705, 6976020, 1600114])
        (.dom1 12544 10752 16384 12 9 [3866705, 6976020, 1600114])
        (.dom1 14336 5120 12544 10 9 [3615820, 6913581, 864198])
        (.dom1 14336 8704 16384 10 9 [3615820, 6913581, 864198]))))

theorem ok_p44 : checkProfile true [1, 2, 6] tree_p44 = true := by rfl

def tree_p45 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 8333334, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(1, 3490512, (.gap 0 true true)), (3, 8163265, (.gap 2 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(1, 3163841, (.gap 0 true true)), (3, 8163265, (.gap 2 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.dom1 9216 5760 6912 14 8 [3444977, 8827752, 3014355])
          (.prove 8192 4608 8448 [(1, 3444976, (.gap 0 true false)), (3, 7566924, (.gap 2 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(1, 3444976, (.gap 0 true false)), (3, 8120699, (.gap 2 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(1, 3295194, (.gap 0 true false)), (3, 7034566, (.gap 2 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(1, 3295194, (.gap 0 true false)), (3, 7662804, (.gap 2 true false)), (6, 2631578, (.gap 5 true false))]))
        (.split8
          .geom
          .geom
          (.dom1 9216 6912 8064 14 8 [3444977, 8827752, 3014355])
          (.dom1 9216 8064 9216 14 8 [3444977, 8827752, 3014355])
          (.prove 8192 6912 11008 [(1, 3444976, (.gap 0 true false)), (3, 8531750, (.gap 2 true false)), (6, 1910582, (.gap 5 true false))])
          (.prove 8192 8064 12288 [(1, 3444976, (.gap 0 true false)), (3, 8578553, (.gap 2 true false)), (6, 1536000, (.gap 5 true false))])
          (.prove 9216 5888 9984 [(1, 3295194, (.gap 0 true false)), (3, 8136170, (.gap 2 true false)), (6, 2356906, (.gap 5 true false))])
          (.prove 9216 7040 11264 [(1, 3295194, (.gap 0 true false)), (3, 8511161, (.gap 2 true false)), (6, 1976744, (.gap 5 true false))]))
        (.dom1 10240 5120 7680 14 9 [3508772, 9210527, 2631579])
        (.dom1 10240 7680 10240 14 9 [3508772, 9210527, 2631579])
        (.prove 8192 5120 12544 [(1, 3490512, (.gap 0 true true)), (3, 7811764, (.gap 2 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(1, 3163841, (.gap 0 true true)), (3, 8728552, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(1, 3354297, (.gap 0 true false)), (3, 7307692, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(1, 3354297, (.gap 0 true false)), (3, 7955167, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(1, 3534136, (.gap 0 true false)), (3, 8041836, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(1, 3534136, (.gap 0 true false)), (3, 8617657, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(1, 3534136, (.gap 0 true false)), (3, 8041836, (.gap 2 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(1, 3534136, (.gap 0 true false)), (3, 8617657, (.gap 2 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(1, 3378119, (.gap 0 true false)), (3, 7566924, (.gap 2 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(1, 3378119, (.gap 0 true false)), (3, 8226868, (.gap 2 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(1, 3200000, (.gap 0 true false)), (3, 7966804, (.gap 2 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(1, 3529411, (.gap 0 true false)), (3, 8175182, (.gap 2 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(1, 2926829, (.gap 0 false true)), (3, 8175182, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.split8
          (.prove 12288 5120 9344 [(1, 3374340, (.gap 0 true false)), (3, 7811764, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 11008 [(1, 3374340, (.gap 0 true false)), (3, 8477491, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 6656 8320 [(1, 3501683, (.gap 0 true false)), (3, 8456755, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 8320 9984 [(1, 3501683, (.gap 0 true false)), (3, 9029650, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 10816 [(1, 3501683, (.gap 0 true true)), (3, 8456755, (.gap 2 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 12288 8320 12544 [(1, 3501683, (.gap 0 true true)), (3, 9029650, (.gap 2 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 13312 5632 9984 [(1, 3349436, (.gap 0 true false)), (3, 8041836, (.gap 2 true false)), (6, 864197, (.gap 5 true false))])
          (.prove 13312 7296 11776 [(1, 3349436, (.gap 0 true true)), (3, 8706840, (.gap 2 true true)), (6, 864197, (.gap 5 true true))]))
        (.prove 12288 7168 16384 [(1, 3163841, (.gap 0 true true)), (3, 8556149, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(1, 3456790, (.gap 0 true false)), (3, 8641425, (.gap 2 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(1, 3456790, (.gap 0 true false)), (3, 9513860, (.gap 2 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(1, 3456790, (.gap 0 false true)), (3, 8641425, (.gap 2 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(1, 3163841, (.gap 0 true true)), (3, 7811764, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(1, 3163841, (.gap 0 true true)), (3, 9037227, (.gap 2 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p45 : checkProfile true [1, 3, 6] tree_p45 = true := by rfl

def tree_p46 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 8 7 [3333334, 6666667, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.dom1 6400 7168 12544 14 7 [4372954, 7588889, 3483275])
        (.dom1 6400 9728 16384 14 7 [4372954, 7588889, 3483275]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.dom1 8192 0 16384 13 7 [4137932, 7586207, 3333334])
      .geom
      (.dom1 12288 6144 12288 10 6 [3529412, 7058824, 1764706])
      .geom
      (.split8
        (.dom1 9216 8192 12544 14 8 [4202627, 7748593, 2682927])
        (.dom1 9216 11264 16384 14 8 [4202627, 7748593, 2682927])
        (.dom1 10240 6144 12544 13 8 [4057972, 7681160, 2246377])
        (.dom1 10240 9216 16384 13 8 [4057972, 7681160, 2246377])
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.dom1 12288 2048 16384 12 8 [3902440, 7560976, 1764706])))

theorem ok_p46 : checkProfile true [1, 4, 6] tree_p46 = true := by rfl

def tree_p47 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 7 5 [3333334, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.dom1 6400 7168 12544 12 4 [4372954, 5760855, 3483275])
        (.dom1 6400 9728 16384 12 4 [4372954, 5760855, 3483275]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.dom1 8192 0 16384 12 4 [4444445, 5714286, 3333334]))

theorem ok_p47 : checkProfile true [1, 5, 6] tree_p47 = true := by rfl

def tree_p48 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 8333334, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(2, 6281975, (.gap 1 true false)), (3, 7566924, (.gap 2 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(2, 6015767, (.gap 1 true false)), (3, 7034566, (.gap 2 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(2, 6295012, (.gap 1 true false)), (3, 7662804, (.gap 2 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(2, 6060606, (.gap 1 true false)), (3, 7272727, (.gap 2 true false)), (6, 1342281, (.gap 5 true false))])
        (.prove 10240 5120 7680 [(2, 6373165, (.gap 1 true false)), (3, 7811764, (.gap 2 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(2, 6616805, (.gap 1 true false)), (3, 8728552, (.gap 2 true false)), (6, 2246376, (.gap 5 true false))])
        (.prove 8192 5120 12544 [(2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(2, 6616805, (.gap 1 true true)), (3, 8728552, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(2, 6153846, (.gap 1 true false)), (3, 7307692, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(2, 6422520, (.gap 1 true false)), (3, 7955167, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(2, 6501922, (.gap 1 true false)), (3, 8041836, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(2, 6689825, (.gap 1 true false)), (3, 8617657, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(2, 6501922, (.gap 1 true false)), (3, 8041836, (.gap 2 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(2, 6689825, (.gap 1 true false)), (3, 8617657, (.gap 2 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(2, 6281975, (.gap 1 true false)), (3, 7566924, (.gap 2 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(2, 6536275, (.gap 1 true false)), (3, 8226868, (.gap 2 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(2, 6343937, (.gap 1 true false)), (3, 7966804, (.gap 2 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(2, 6423357, (.gap 1 true false)), (3, 8175182, (.gap 2 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(2, 6423357, (.gap 1 false true)), (3, 8175182, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.split8
          (.prove 12288 5120 9344 [(2, 6400000, (.gap 1 true false)), (3, 7811764, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 11008 [(2, 6636317, (.gap 1 true false)), (3, 8477491, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 6656 8320 [(2, 6677367, (.gap 1 true false)), (3, 8456755, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 8320 9984 [(2, 6833770, (.gap 1 true false)), (3, 9029650, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 10816 [(2, 6677367, (.gap 1 true true)), (3, 8456755, (.gap 2 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 12288 8320 12544 [(2, 6833770, (.gap 1 true true)), (3, 9029650, (.gap 2 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 13312 5632 9984 [(2, 6501922, (.gap 1 true false)), (3, 8041836, (.gap 2 true false)), (6, 864197, (.gap 5 true false))])
          (.prove 13312 7296 11776 [(2, 6722814, (.gap 1 true true)), (3, 8706840, (.gap 2 true true)), (6, 864197, (.gap 5 true true))]))
        (.prove 12288 7168 16384 [(2, 6559714, (.gap 1 true true)), (3, 8556149, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(2, 6706586, (.gap 1 true false)), (3, 8641425, (.gap 2 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(2, 6779661, (.gap 1 true false)), (3, 9513860, (.gap 2 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(2, 6706586, (.gap 1 false true)), (3, 8641425, (.gap 2 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(2, 6666666, (.gap 1 false true)), (3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(2, 6666666, (.gap 1 true true)), (3, 9037227, (.gap 2 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p48 : checkProfile true [2, 3, 6] tree_p48 = true := by rfl

def tree_p49 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 6666667, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(2, 6581237, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(2, 6581237, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(2, 6492423, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(2, 6281975, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(2, 6492423, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(2, 6015767, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(2, 6295012, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))]))
        (.split8
          .geom
          .geom
          (.prove 9216 6912 8064 [(2, 6608902, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 9216 8064 9216 [(2, 6654871, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 2829181, (.gap 5 true false))])
          (.prove 8192 6912 11008 [(2, 6608902, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 1910582, (.gap 5 true false))])
          (.prove 8192 8064 12288 [(2, 6654871, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 1536000, (.gap 5 true false))])
          (.prove 9216 5888 9984 [(2, 6458358, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 2356906, (.gap 5 true false))])
          (.prove 9216 7040 11264 [(2, 6544296, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 1976744, (.gap 5 true false))]))
        (.prove 10240 5120 7680 [(2, 6373165, (.gap 1 true false)), (4, 7017543, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(2, 6616805, (.gap 1 true false)), (4, 7017543, (.gap 3 true false)), (6, 2246376, (.gap 5 true false))])
        (.prove 8192 5120 12544 [(2, 6373165, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(2, 6616805, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 10240 3072 11264 [(2, 5867970, (.gap 1 true true)), (4, 6528117, (.gap 3 true true)), (6, 1448516, (.gap 5 true true))])
        (.prove 10240 5632 14336 [(2, 6343937, (.gap 1 true false)), (4, 6560000, (.gap 3 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.dom1 12288 6144 12288 11 11 [7058824, 7058824, 1764706])
      .geom
      (.split8
        (.prove 9216 8192 12544 [(2, 6821705, (.gap 1 false true)), (4, 6998068, (.gap 3 false true)), (6, 1228070, (.gap 5 false true))])
        (.prove 9216 11264 16384 [(2, 6666666, (.gap 1 false true)), (4, 6327683, (.gap 3 false true)), (6, 0, (.gap 5 false true))])
        (.prove 10240 6144 12544 [(2, 6557377, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 10240 9216 16384 [(2, 6666666, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.split8
        (.prove 12288 4096 12544 [(2, 6153846, (.gap 1 true true)), (4, 6510067, (.gap 3 true true)), (6, 864197, (.gap 5 true true))])
        (.prove 12288 7168 16384 [(2, 6559714, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.dom1 14336 7168 10752 10 9 [6913581, 6913581, 864198])
        (.dom1 14336 10752 14336 10 9 [6913581, 6913581, 864198])
        (.dom1 12544 7168 12544 12 9 [6976020, 7521005, 1600114])
        (.dom1 12544 10752 16384 12 9 [6976020, 7521005, 1600114])
        (.dom1 14336 5120 12544 11 9 [6913581, 7175142, 864198])
        (.dom1 14336 8704 16384 11 9 [6913581, 7175142, 864198]))))

theorem ok_p49 : checkProfile true [2, 4, 6] tree_p49 = true := by rfl

def tree_p50 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(2, 6581237, (.gap 1 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.split8
          (.split8
            .geom
            .geom
            .geom
            .geom
            .geom
            .geom
            (.dom1 7056 11648 13360 12 7 [6760564, 5624974, 3027683])
            (.dom1 7056 12320 14064 12 7 [6760564, 5624974, 3027683]))
          (.dom2 6400 12032 16128 10 9 [6913680, 4706279, 1814249])
          (.prove 7168 9728 13952 [(2, 6716049, (.gap 1 true true)), (5, 4020436, (.gap 4 true true)), (6, 710418, (.gap 5 true true))])
          (.dom2 7168 11008 15360 10 9 [6944337, 4978588, 2237825])
          .geom
          .geom
          (.dom2 7744 11520 14400 11 10 [6989476, 4829751, 1867092])
          (.dom2 7744 12928 16384 10 9 [6902038, 4447626, 1438945])))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(2, 6492423, (.gap 1 true false)), (5, 4952153, (.gap 4 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(2, 6281975, (.gap 1 true false)), (5, 4952153, (.gap 4 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(2, 6492423, (.gap 1 true false)), (5, 4952153, (.gap 4 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(2, 6015767, (.gap 1 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(2, 6295012, (.gap 1 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))]))
        (.split8
          .geom
          .geom
          (.prove 9216 6912 8064 [(2, 6608902, (.gap 1 true false)), (5, 4952153, (.gap 4 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 9216 8064 9216 [(2, 6654871, (.gap 1 true false)), (5, 4952153, (.gap 4 true false)), (6, 2829181, (.gap 5 true false))])
          (.prove 8192 6912 11008 [(2, 6608902, (.gap 1 true false)), (5, 4941085, (.gap 4 true false)), (6, 1910582, (.gap 5 true false))])
          (.prove 8192 8064 12288 [(2, 6654871, (.gap 1 true false)), (5, 4608000, (.gap 4 true false)), (6, 1536000, (.gap 5 true false))])
          (.prove 9216 5888 9984 [(2, 6458358, (.gap 1 true false)), (5, 4668192, (.gap 4 true false)), (6, 2356906, (.gap 5 true false))])
          (.prove 9216 7040 11264 [(2, 6544296, (.gap 1 true false)), (5, 4668192, (.gap 4 true false)), (6, 1976744, (.gap 5 true false))]))
        (.prove 10240 5120 7680 [(2, 6373165, (.gap 1 true false)), (5, 4824561, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(2, 6616805, (.gap 1 true false)), (5, 4824561, (.gap 4 true false)), (6, 2246376, (.gap 5 true false))])
        (.split8
          (.prove 8192 6144 10112 [(2, 6594360, (.gap 1 true true)), (5, 5074903, (.gap 4 true true)), (6, 1903950, (.gap 5 true true))])
          (.prove 8192 7424 11520 [(2, 6738511, (.gap 1 true false)), (5, 4739943, (.gap 4 true false)), (6, 1476487, (.gap 5 true false))])
          (.prove 9216 5120 9088 [(2, 6400000, (.gap 1 true false)), (5, 4824561, (.gap 4 true false)), (6, 2365131, (.gap 5 true false))])
          (.prove 9216 6400 10496 [(2, 6597938, (.gap 1 true false)), (5, 4824561, (.gap 4 true false)), (6, 1941987, (.gap 5 true false))])
          (.prove 8192 7680 10816 [(2, 6815584, (.gap 1 true true)), (5, 4875879, (.gap 4 true true)), (6, 1797235, (.gap 5 true true))])
          (.prove 8192 9088 12544 [(2, 6893424, (.gap 1 true true)), (5, 4415824, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
          (.prove 9216 6656 10752 [(2, 6677367, (.gap 1 true true)), (5, 4894659, (.gap 4 true true)), (6, 1807566, (.gap 5 true true))])
          (.prove 9216 8064 12288 [(2, 6809131, (.gap 1 true true)), (5, 4499121, (.gap 4 true true)), (6, 1275167, (.gap 5 true true))]))
        (.split8
          (.prove 8192 8704 12928 [(2, 6796204, (.gap 1 true false)), (5, 4360704, (.gap 4 true false)), (6, 1056760, (.gap 5 true false))])
          (.prove 8192 9984 14336 [(2, 6779661, (.gap 1 true false)), (5, 3958641, (.gap 4 true false)), (6, 649926, (.gap 5 true false))])
          (.prove 9216 7680 11904 [(2, 6700791, (.gap 1 true false)), (5, 4681321, (.gap 4 true false)), (6, 1513425, (.gap 5 true false))])
          (.prove 9216 8960 13312 [(2, 6728257, (.gap 1 true false)), (5, 4292307, (.gap 4 true false)), (6, 1092307, (.gap 5 true false))])
          (.prove 8192 10496 14400 [(2, 6850789, (.gap 1 true true)), (5, 3866788, (.gap 4 true true)), (6, 622406, (.gap 5 true true))])
          (.dom2 8192 11904 16384 10 9 [6914007, 4741773, 1867591])
          (.prove 9216 9472 13824 [(2, 6848317, (.gap 1 true true)), (5, 4063854, (.gap 4 true true)), (6, 735016, (.gap 5 true true))])
          (.dom2 9216 10880 15360 10 9 [6949054, 5010907, 2290151]))
        (.split8
          (.prove 10240 4096 8064 [(2, 6153846, (.gap 1 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(2, 6422520, (.gap 1 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(2, 6501922, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(2, 6689825, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(2, 6501922, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(2, 6689825, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 1593406, (.gap 5 true false))])
          (.split8
            .geom
            (.prove 11264 5824 7872 [(2, 6537696, (.gap 1 true false)), (5, 4472263, (.gap 4 true false)), (6, 1988472, (.gap 5 true false))])
            .geom
            (.prove 11776 6624 7360 [(2, 6672454, (.gap 1 true false)), (5, 4529298, (.gap 4 true false)), (6, 1988472, (.gap 5 true false))])
            .geom
            (.prove 11264 6624 8704 [(2, 6672454, (.gap 1 true false)), (5, 4529298, (.gap 4 true false)), (6, 1874119, (.gap 5 true false))])
            .geom
            (.prove 11776 6112 8192 [(2, 6588859, (.gap 1 true false)), (5, 4358853, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))]))
          (.prove 11264 6016 10240 [(2, 6536275, (.gap 1 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))]))
        (.split8
          (.prove 10240 6656 10880 [(2, 6574295, (.gap 1 true false)), (5, 4507337, (.gap 4 true false)), (6, 1966918, (.gap 5 true false))])
          (.prove 10240 7936 12288 [(2, 6642630, (.gap 1 true false)), (5, 4507337, (.gap 4 true false)), (6, 1536000, (.gap 5 true false))])
          (.prove 11264 8448 9856 [(2, 6775184, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 9856 11264 [(2, 6780887, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 1976744, (.gap 5 true false))])
          (.prove 10240 8448 12800 [(2, 6775184, (.gap 1 true false)), (5, 4401972, (.gap 4 true false)), (6, 1113851, (.gap 5 true false))])
          (.prove 10240 9856 14336 [(2, 6779661, (.gap 1 true false)), (5, 3958641, (.gap 4 true false)), (6, 649926, (.gap 5 true false))])
          (.prove 11264 7424 11776 [(2, 6672133, (.gap 1 true false)), (5, 4299424, (.gap 4 true false)), (6, 1570389, (.gap 5 true false))])
          (.prove 11264 8832 13312 [(2, 6719070, (.gap 1 true false)), (5, 4292307, (.gap 4 true false)), (6, 1092307, (.gap 5 true false))])))
      .geom
      (.dom1 12288 6144 12288 11 11 [7058824, 4411765, 1764706])
      .geom
      (.split8
        (.prove 9216 8192 12544 [(2, 6821705, (.gap 1 false true)), (5, 4325644, (.gap 4 false true)), (6, 1228070, (.gap 5 false true))])
        (.dom2 9216 11264 16384 11 10 [7006370, 4913113, 2132702])
        (.prove 10240 6144 12544 [(2, 6557377, (.gap 1 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.split8
          (.prove 10240 10240 14400 [(2, 6850789, (.gap 1 true true)), (5, 3866788, (.gap 4 true true)), (6, 622406, (.gap 5 true true))])
          (.dom2 10240 11776 16384 10 9 [6917294, 4776873, 1920839])
          (.prove 11264 9216 13696 [(2, 6832740, (.gap 1 true true)), (5, 4107041, (.gap 4 true true)), (6, 759358, (.gap 5 true true))])
          (.dom2 11264 10752 15360 10 9 [6953798, 5043299, 2342307])
          (.dom1 10816 12032 14400 12 10 [7032968, 4993797, 1995038])
          (.dom1 10816 13696 16384 12 10 [7032968, 4993797, 1995038])
          (.dom1 11264 11008 14400 11 10 [7037702, 4869110, 1797557])
          (.dom1 11264 12672 16384 11 10 [7037702, 4869110, 1797557]))
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.dom1 12288 2048 16384 11 11 [7058824, 4634147, 1764706])))

theorem ok_p50 : checkProfile true [2, 5, 6] tree_p50 = true := by rfl

def tree_p51 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [8333334, 6666667, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(3, 8163265, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(3, 8163265, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.dom1 9216 5760 6912 14 8 [8827752, 6889953, 3014355])
          (.prove 8192 4608 8448 [(3, 7566924, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(3, 8120699, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(3, 7034566, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(3, 7662804, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(3, 7272727, (.gap 2 true false)), (4, 6380952, (.gap 3 true false)), (6, 1342281, (.gap 5 true false))])
        (.dom1 10240 5120 7680 14 9 [9210527, 7017544, 2631579])
        (.dom1 10240 7680 10240 14 9 [9210527, 7017544, 2631579])
        (.prove 8192 5120 12544 [(3, 7811764, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(3, 8728552, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(3, 7307692, (.gap 2 true false)), (4, 6813417, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(3, 7955167, (.gap 2 true false)), (4, 6813417, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(3, 8041836, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(3, 8617657, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(3, 8041836, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(3, 8617657, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(3, 7566924, (.gap 2 true false)), (4, 6833013, (.gap 3 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(3, 8226868, (.gap 2 true false)), (4, 6833013, (.gap 3 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(3, 7966804, (.gap 2 true false)), (4, 6560000, (.gap 3 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(3, 8175182, (.gap 2 true false)), (4, 7058823, (.gap 3 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(3, 8175182, (.gap 2 false true)), (4, 5853658, (.gap 3 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.split8
          (.prove 12288 5120 9344 [(3, 7811764, (.gap 2 true false)), (4, 6801405, (.gap 3 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 11008 [(3, 8477491, (.gap 2 true false)), (4, 6801405, (.gap 3 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 6656 8320 [(3, 8456755, (.gap 2 true false)), (4, 7003367, (.gap 3 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 8320 9984 [(3, 9029650, (.gap 2 true false)), (4, 7003367, (.gap 3 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 10816 [(3, 8456755, (.gap 2 true true)), (4, 7003367, (.gap 3 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 12288 8320 12544 [(3, 9029650, (.gap 2 true true)), (4, 7003367, (.gap 3 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 13312 5632 9984 [(3, 8041836, (.gap 2 true false)), (4, 6731078, (.gap 3 true false)), (6, 864197, (.gap 5 true false))])
          (.prove 13312 7296 11776 [(3, 8706840, (.gap 2 true true)), (4, 6731078, (.gap 3 true true)), (6, 864197, (.gap 5 true true))]))
        (.prove 12288 7168 16384 [(3, 8556149, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(3, 8641425, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(3, 9513860, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(3, 8641425, (.gap 2 false true)), (4, 6913580, (.gap 3 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(3, 7811764, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(3, 9037227, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p51 : checkProfile true [3, 4, 6] tree_p51 = true := by rfl

def tree_p52 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [8333334, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(3, 8163265, (.gap 2 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(3, 8163265, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.dom1 9216 5760 6912 14 8 [8827752, 4952154, 3014355])
          (.prove 8192 4608 8448 [(3, 7566924, (.gap 2 true false)), (5, 4952153, (.gap 4 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(3, 8120699, (.gap 2 true false)), (5, 4952153, (.gap 4 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(3, 7034566, (.gap 2 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(3, 7662804, (.gap 2 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(3, 7272727, (.gap 2 true false)), (5, 4476190, (.gap 4 true false)), (6, 1342281, (.gap 5 true false))])
        (.dom1 10240 5120 7680 14 9 [9210527, 4824562, 2631579])
        (.dom1 10240 7680 10240 14 9 [9210527, 4824562, 2631579])
        (.prove 8192 5120 12544 [(3, 7811764, (.gap 2 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(3, 8728552, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(3, 7307692, (.gap 2 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(3, 7955167, (.gap 2 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(3, 8041836, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(3, 8617657, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(3, 8041836, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(3, 8617657, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(3, 7566924, (.gap 2 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(3, 8226868, (.gap 2 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(3, 7966804, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(3, 8175182, (.gap 2 true false)), (5, 4411764, (.gap 4 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(3, 8175182, (.gap 2 false true)), (5, 2926829, (.gap 4 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.split8
          (.prove 12288 5120 9344 [(3, 7811764, (.gap 2 true false)), (5, 4059753, (.gap 4 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 11008 [(3, 8477491, (.gap 2 true false)), (5, 4059753, (.gap 4 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 6656 8320 [(3, 8456755, (.gap 2 true false)), (5, 4158249, (.gap 4 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 8320 9984 [(3, 9029650, (.gap 2 true false)), (5, 4158249, (.gap 4 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 10816 [(3, 8456755, (.gap 2 true true)), (5, 4158249, (.gap 4 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 12288 8320 12544 [(3, 9029650, (.gap 2 true true)), (5, 4158249, (.gap 4 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 13312 5632 9984 [(3, 8041836, (.gap 2 true false)), (5, 3800322, (.gap 4 true false)), (6, 864197, (.gap 5 true false))])
          (.prove 13312 7296 11776 [(3, 8706840, (.gap 2 true true)), (5, 3800322, (.gap 4 true true)), (6, 864197, (.gap 5 true true))]))
        (.prove 12288 7168 16384 [(3, 8556149, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(3, 8641425, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(3, 9513860, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(3, 8641425, (.gap 2 false true)), (5, 3888888, (.gap 4 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(3, 7811764, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(3, 9037227, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p52 : checkProfile true [3, 5, 6] tree_p52 = true := by rfl

def tree_p53 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 8 7 [6666667, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.split8
          (.dom1 6400 8192 10816 12 6 [7417841, 5694758, 3291273])
          (.dom1 6400 9472 12544 12 6 [7417841, 5694758, 3291273])
          (.dom1 7168 7168 10816 12 7 [7448037, 5610329, 3037038])
          (.dom1 7168 8448 12544 12 7 [7448037, 5610329, 3037038])
          .geom
          .geom
          (.dom1 7744 8704 10816 13 7 [7586863, 5595219, 2948625])
          (.dom1 7744 10112 12544 13 7 [7586863, 5595219, 2948625]))
        (.dom2 6400 9728 16384 16 9 [7799917, 5291539, 2752180]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.dom1 8192 0 16384 13 7 [7586207, 5517242, 3333334])
      .geom
      (.dom1 12288 6144 12288 10 6 [7058824, 4411765, 1764706])
      .geom
      (.split8
        (.dom1 9216 8192 12544 14 8 [7748593, 5384616, 2682927])
        (.dom1 9216 11264 16384 14 8 [7748593, 5384616, 2682927])
        (.dom1 10240 6144 12544 13 8 [7681160, 5144928, 2246377])
        (.dom1 10240 9216 16384 13 8 [7681160, 5144928, 2246377])
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.dom1 12288 2048 16384 12 8 [7560976, 4634147, 1764706])))

theorem ok_p53 : checkProfile true [4, 5, 6] tree_p53 = true := by rfl

def tree_p54 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 6666667, 8333334, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(1, 3490512, (.gap 0 true true)), (2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(1, 3444976, (.gap 0 true false)), (2, 6281975, (.gap 1 true false)), (3, 7566924, (.gap 2 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(1, 3295194, (.gap 0 true false)), (2, 6015767, (.gap 1 true false)), (3, 7034566, (.gap 2 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(1, 3295194, (.gap 0 true false)), (2, 6295012, (.gap 1 true false)), (3, 7662804, (.gap 2 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(1, 3047619, (.gap 0 true false)), (2, 6060606, (.gap 1 true false)), (3, 7272727, (.gap 2 true false)), (6, 1342281, (.gap 5 true false))])
        (.prove 10240 5120 7680 [(1, 3508771, (.gap 0 true false)), (2, 6373165, (.gap 1 true false)), (3, 7811764, (.gap 2 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(1, 3508771, (.gap 0 true false)), (2, 6616805, (.gap 1 true false)), (3, 8728552, (.gap 2 true false)), (6, 2246376, (.gap 5 true false))])
        (.prove 8192 5120 12544 [(1, 3490512, (.gap 0 true true)), (2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(2, 6616805, (.gap 1 true true)), (3, 8728552, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(1, 3354297, (.gap 0 true false)), (2, 6153846, (.gap 1 true false)), (3, 7307692, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(1, 3354297, (.gap 0 true false)), (2, 6422520, (.gap 1 true false)), (3, 7955167, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(1, 3534136, (.gap 0 true false)), (2, 6501922, (.gap 1 true false)), (3, 8041836, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(1, 3534136, (.gap 0 true false)), (2, 6689825, (.gap 1 true false)), (3, 8617657, (.gap 2 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(1, 3534136, (.gap 0 true false)), (2, 6501922, (.gap 1 true false)), (3, 8041836, (.gap 2 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(1, 3534136, (.gap 0 true false)), (2, 6689825, (.gap 1 true false)), (3, 8617657, (.gap 2 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(1, 3378119, (.gap 0 true false)), (2, 6281975, (.gap 1 true false)), (3, 7566924, (.gap 2 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(1, 3378119, (.gap 0 true false)), (2, 6536275, (.gap 1 true false)), (3, 8226868, (.gap 2 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(1, 3200000, (.gap 0 true false)), (2, 6343937, (.gap 1 true false)), (3, 7966804, (.gap 2 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(1, 3529411, (.gap 0 true false)), (2, 6423357, (.gap 1 true false)), (3, 8175182, (.gap 2 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(2, 6423357, (.gap 1 false true)), (3, 8175182, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.split8
          (.prove 12288 5120 9344 [(1, 3374340, (.gap 0 true false)), (2, 6400000, (.gap 1 true false)), (3, 7811764, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 11008 [(1, 3374340, (.gap 0 true false)), (2, 6636317, (.gap 1 true false)), (3, 8477491, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 6656 8320 [(1, 3501683, (.gap 0 true false)), (2, 6677367, (.gap 1 true false)), (3, 8456755, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 8320 9984 [(1, 3501683, (.gap 0 true false)), (2, 6833770, (.gap 1 true false)), (3, 9029650, (.gap 2 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 10816 [(1, 3501683, (.gap 0 true true)), (2, 6677367, (.gap 1 true true)), (3, 8456755, (.gap 2 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 12288 8320 12544 [(1, 3501683, (.gap 0 true true)), (2, 6833770, (.gap 1 true true)), (3, 9029650, (.gap 2 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 13312 5632 9984 [(1, 3349436, (.gap 0 true false)), (2, 6501922, (.gap 1 true false)), (3, 8041836, (.gap 2 true false)), (6, 864197, (.gap 5 true false))])
          (.prove 13312 7296 11776 [(2, 6722814, (.gap 1 true true)), (3, 8706840, (.gap 2 true true)), (6, 864197, (.gap 5 true true))]))
        (.prove 12288 7168 16384 [(2, 6559714, (.gap 1 true true)), (3, 8556149, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(1, 3456790, (.gap 0 true false)), (2, 6706586, (.gap 1 true false)), (3, 8641425, (.gap 2 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(1, 3456790, (.gap 0 true false)), (2, 6779661, (.gap 1 true false)), (3, 9513860, (.gap 2 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(1, 3456790, (.gap 0 false true)), (2, 6706586, (.gap 1 false true)), (3, 8641425, (.gap 2 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(2, 6666666, (.gap 1 false true)), (3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(2, 6666666, (.gap 1 true true)), (3, 9037227, (.gap 2 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p54 : checkProfile true [1, 2, 3, 6] tree_p54 = true := by rfl

def tree_p55 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 6666667, 6666667, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(1, 3490512, (.gap 0 true true)), (2, 6581237, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(2, 6581237, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(1, 3444976, (.gap 0 true false)), (2, 6281975, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(1, 3295194, (.gap 0 true false)), (2, 6015767, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(1, 3295194, (.gap 0 true false)), (2, 6295012, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))]))
        (.split8
          .geom
          .geom
          (.prove 9216 6912 8064 [(1, 3444976, (.gap 0 true false)), (2, 6608902, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 9216 8064 9216 [(1, 3444976, (.gap 0 true false)), (2, 6654871, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 2829181, (.gap 5 true false))])
          (.prove 8192 6912 11008 [(1, 3444976, (.gap 0 true false)), (2, 6608902, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 1910582, (.gap 5 true false))])
          (.prove 8192 8064 12288 [(1, 3444976, (.gap 0 true false)), (2, 6654871, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 1536000, (.gap 5 true false))])
          (.prove 9216 5888 9984 [(1, 3295194, (.gap 0 true false)), (2, 6458358, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 2356906, (.gap 5 true false))])
          (.prove 9216 7040 11264 [(1, 3295194, (.gap 0 true false)), (2, 6544296, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 1976744, (.gap 5 true false))]))
        (.prove 10240 5120 7680 [(1, 3508771, (.gap 0 true false)), (2, 6373165, (.gap 1 true false)), (4, 7017543, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(1, 3508771, (.gap 0 true false)), (2, 6616805, (.gap 1 true false)), (4, 7017543, (.gap 3 true false)), (6, 2246376, (.gap 5 true false))])
        (.prove 8192 5120 12544 [(1, 3490512, (.gap 0 true true)), (2, 6373165, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(2, 6616805, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 10240 3072 11264 [(1, 3200000, (.gap 0 true true)), (2, 5867970, (.gap 1 true true)), (4, 6528117, (.gap 3 true true)), (6, 1448516, (.gap 5 true true))])
        (.prove 10240 5632 14336 [(1, 3200000, (.gap 0 true false)), (2, 6343937, (.gap 1 true false)), (4, 6560000, (.gap 3 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.dom1 12288 6144 12288 11 11 [3529412, 7058824, 7058824, 1764706])
      .geom
      (.split8
        (.prove 9216 8192 12544 [(1, 3490512, (.gap 0 false true)), (2, 6821705, (.gap 1 false true)), (4, 6998068, (.gap 3 false true)), (6, 1228070, (.gap 5 false true))])
        (.prove 9216 11264 16384 [(2, 6666666, (.gap 1 false true)), (4, 6327683, (.gap 3 false true)), (6, 0, (.gap 5 false true))])
        (.prove 10240 6144 12544 [(1, 3490512, (.gap 0 true true)), (2, 6557377, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 10240 9216 16384 [(2, 6666666, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.split8
        (.prove 12288 4096 12544 [(1, 3221476, (.gap 0 true true)), (2, 6153846, (.gap 1 true true)), (4, 6510067, (.gap 3 true true)), (6, 864197, (.gap 5 true true))])
        (.prove 12288 7168 16384 [(2, 6559714, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.dom1 14336 7168 10752 10 9 [3456791, 6913581, 6913581, 864198])
        (.dom1 14336 10752 14336 10 9 [3456791, 6913581, 6913581, 864198])
        (.dom1 12544 7168 12544 12 9 [3866705, 6976020, 7521005, 1600114])
        (.dom1 12544 10752 16384 12 9 [3866705, 6976020, 7521005, 1600114])
        (.dom1 14336 5120 12544 11 9 [3615820, 6913581, 7175142, 864198])
        (.dom1 14336 8704 16384 11 9 [3615820, 6913581, 7175142, 864198]))))

theorem ok_p55 : checkProfile true [1, 2, 4, 6] tree_p55 = true := by rfl

def tree_p56 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 6666667, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(1, 3490512, (.gap 0 true true)), (2, 6581237, (.gap 1 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.split8
          (.split8
            .geom
            .geom
            .geom
            .geom
            .geom
            .geom
            (.dom1 7056 11648 13360 12 7 [4146243, 6760564, 5624974, 3027683])
            (.dom1 7056 12320 14064 12 7 [4146243, 6760564, 5624974, 3027683]))
          (.dom2 6400 12032 16128 12 9 [3938083, 6913680, 4706279, 1814249])
          (.prove 7168 9728 13952 [(1, 3512950, (.gap 0 true true)), (2, 6716049, (.gap 1 true true)), (5, 4020436, (.gap 4 true true)), (6, 710418, (.gap 5 true true))])
          (.dom2 7168 11008 15360 13 9 [4079275, 6944337, 4978588, 2237825])
          .geom
          .geom
          (.dom2 7744 11520 14400 13 10 [3950211, 6989476, 4829751, 1867092])
          (.dom2 7744 12928 16384 11 9 [3812982, 6902038, 4447626, 1438945])))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (5, 4952153, (.gap 4 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(1, 3444976, (.gap 0 true false)), (2, 6281975, (.gap 1 true false)), (5, 4952153, (.gap 4 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (5, 4952153, (.gap 4 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(1, 3295194, (.gap 0 true false)), (2, 6015767, (.gap 1 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(1, 3295194, (.gap 0 true false)), (2, 6295012, (.gap 1 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))]))
        (.split8
          .geom
          .geom
          (.prove 9216 6912 8064 [(1, 3444976, (.gap 0 true false)), (2, 6608902, (.gap 1 true false)), (5, 4952153, (.gap 4 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 9216 8064 9216 [(1, 3444976, (.gap 0 true false)), (2, 6654871, (.gap 1 true false)), (5, 4952153, (.gap 4 true false)), (6, 2829181, (.gap 5 true false))])
          (.prove 8192 6912 11008 [(1, 3444976, (.gap 0 true false)), (2, 6608902, (.gap 1 true false)), (5, 4941085, (.gap 4 true false)), (6, 1910582, (.gap 5 true false))])
          (.prove 8192 8064 12288 [(1, 3444976, (.gap 0 true false)), (2, 6654871, (.gap 1 true false)), (5, 4608000, (.gap 4 true false)), (6, 1536000, (.gap 5 true false))])
          (.prove 9216 5888 9984 [(1, 3295194, (.gap 0 true false)), (2, 6458358, (.gap 1 true false)), (5, 4668192, (.gap 4 true false)), (6, 2356906, (.gap 5 true false))])
          (.prove 9216 7040 11264 [(1, 3295194, (.gap 0 true false)), (2, 6544296, (.gap 1 true false)), (5, 4668192, (.gap 4 true false)), (6, 1976744, (.gap 5 true false))]))
        (.prove 10240 5120 7680 [(1, 3508771, (.gap 0 true false)), (2, 6373165, (.gap 1 true false)), (5, 4824561, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(1, 3508771, (.gap 0 true false)), (2, 6616805, (.gap 1 true false)), (5, 4824561, (.gap 4 true false)), (6, 2246376, (.gap 5 true false))])
        (.split8
          (.prove 8192 6144 10112 [(1, 3661327, (.gap 0 true true)), (2, 6594360, (.gap 1 true true)), (5, 5074903, (.gap 4 true true)), (6, 1903950, (.gap 5 true true))])
          (.prove 8192 7424 11520 [(1, 3661327, (.gap 0 true false)), (2, 6738511, (.gap 1 true false)), (5, 4739943, (.gap 4 true false)), (6, 1476487, (.gap 5 true false))])
          (.prove 9216 5120 9088 [(1, 3508771, (.gap 0 true false)), (2, 6400000, (.gap 1 true false)), (5, 4824561, (.gap 4 true false)), (6, 2365131, (.gap 5 true false))])
          (.prove 9216 6400 10496 [(1, 3508771, (.gap 0 true false)), (2, 6597938, (.gap 1 true false)), (5, 4824561, (.gap 4 true false)), (6, 1941987, (.gap 5 true false))])
          (.prove 8192 7680 10816 [(1, 3753178, (.gap 0 true true)), (2, 6815584, (.gap 1 true true)), (5, 4875879, (.gap 4 true true)), (6, 1797235, (.gap 5 true true))])
          (.prove 8192 9088 12544 [(1, 3616998, (.gap 0 true true)), (2, 6893424, (.gap 1 true true)), (5, 4415824, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
          (.prove 9216 6656 10752 [(1, 3689727, (.gap 0 true true)), (2, 6677367, (.gap 1 true true)), (5, 4894659, (.gap 4 true true)), (6, 1807566, (.gap 5 true true))])
          (.prove 9216 8064 12288 [(1, 3655536, (.gap 0 true true)), (2, 6809131, (.gap 1 true true)), (5, 4499121, (.gap 4 true true)), (6, 1275167, (.gap 5 true true))]))
        (.split8
          (.prove 8192 8704 12928 [(1, 3661327, (.gap 0 true false)), (2, 6796204, (.gap 1 true false)), (5, 4360704, (.gap 4 true false)), (6, 1056760, (.gap 5 true false))])
          (.prove 8192 9984 14336 [(1, 3545051, (.gap 0 true false)), (2, 6779661, (.gap 1 true false)), (5, 3958641, (.gap 4 true false)), (6, 649926, (.gap 5 true false))])
          (.prove 9216 7680 11904 [(1, 3508771, (.gap 0 true false)), (2, 6700791, (.gap 1 true false)), (5, 4681321, (.gap 4 true false)), (6, 1513425, (.gap 5 true false))])
          (.prove 9216 8960 13312 [(1, 3508771, (.gap 0 true false)), (2, 6728257, (.gap 1 true false)), (5, 4292307, (.gap 4 true false)), (6, 1092307, (.gap 5 true false))])
          (.prove 8192 10496 14400 [(1, 3447459, (.gap 0 true true)), (2, 6850789, (.gap 1 true true)), (5, 3866788, (.gap 4 true true)), (6, 622406, (.gap 5 true true))])
          (.dom2 8192 11904 16384 12 9 [3955864, 6914007, 4741773, 1867591])
          (.prove 9216 9472 13824 [(1, 3531730, (.gap 0 true true)), (2, 6848317, (.gap 1 true true)), (5, 4063854, (.gap 4 true true)), (6, 735016, (.gap 5 true true))])
          (.dom2 9216 10880 15360 13 9 [4096717, 6949054, 5010907, 2290151]))
        (.split8
          (.prove 10240 4096 8064 [(1, 3354297, (.gap 0 true false)), (2, 6153846, (.gap 1 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(1, 3354297, (.gap 0 true false)), (2, 6422520, (.gap 1 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(1, 3534136, (.gap 0 true false)), (2, 6501922, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(1, 3534136, (.gap 0 true false)), (2, 6689825, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(1, 3534136, (.gap 0 true false)), (2, 6501922, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(1, 3534136, (.gap 0 true false)), (2, 6689825, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 1593406, (.gap 5 true false))])
          (.split8
            .geom
            (.prove 11264 5824 7872 [(1, 3456062, (.gap 0 true false)), (2, 6537696, (.gap 1 true false)), (5, 4472263, (.gap 4 true false)), (6, 1988472, (.gap 5 true false))])
            .geom
            (.prove 11776 6624 7360 [(1, 3535062, (.gap 0 true false)), (2, 6672454, (.gap 1 true false)), (5, 4529298, (.gap 4 true false)), (6, 1988472, (.gap 5 true false))])
            .geom
            (.prove 11264 6624 8704 [(1, 3535062, (.gap 0 true false)), (2, 6672454, (.gap 1 true false)), (5, 4529298, (.gap 4 true false)), (6, 1874119, (.gap 5 true false))])
            .geom
            (.prove 11776 6112 8192 [(1, 3457022, (.gap 0 true false)), (2, 6588859, (.gap 1 true false)), (5, 4358853, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))]))
          (.prove 11264 6016 10240 [(1, 3378119, (.gap 0 true false)), (2, 6536275, (.gap 1 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))]))
        (.split8
          (.prove 10240 6656 10880 [(1, 3354297, (.gap 0 true false)), (2, 6574295, (.gap 1 true false)), (5, 4507337, (.gap 4 true false)), (6, 1966918, (.gap 5 true false))])
          (.prove 10240 7936 12288 [(1, 3354297, (.gap 0 true false)), (2, 6642630, (.gap 1 true false)), (5, 4507337, (.gap 4 true false)), (6, 1536000, (.gap 5 true false))])
          (.prove 11264 8448 9856 [(1, 3534136, (.gap 0 true false)), (2, 6775184, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 9856 11264 [(1, 3534136, (.gap 0 true false)), (2, 6780887, (.gap 1 true false)), (5, 4638554, (.gap 4 true false)), (6, 1976744, (.gap 5 true false))])
          (.prove 10240 8448 12800 [(1, 3534136, (.gap 0 true false)), (2, 6775184, (.gap 1 true false)), (5, 4401972, (.gap 4 true false)), (6, 1113851, (.gap 5 true false))])
          (.prove 10240 9856 14336 [(1, 3534136, (.gap 0 true false)), (2, 6779661, (.gap 1 true false)), (5, 3958641, (.gap 4 true false)), (6, 649926, (.gap 5 true false))])
          (.prove 11264 7424 11776 [(1, 3378119, (.gap 0 true false)), (2, 6672133, (.gap 1 true false)), (5, 4299424, (.gap 4 true false)), (6, 1570389, (.gap 5 true false))])
          (.prove 11264 8832 13312 [(1, 3378119, (.gap 0 true false)), (2, 6719070, (.gap 1 true false)), (5, 4292307, (.gap 4 true false)), (6, 1092307, (.gap 5 true false))])))
      .geom
      (.dom1 12288 6144 12288 11 11 [3529412, 7058824, 4411765, 1764706])
      .geom
      (.split8
        (.prove 9216 8192 12544 [(1, 3490512, (.gap 0 false true)), (2, 6821705, (.gap 1 false true)), (5, 4325644, (.gap 4 false true)), (6, 1228070, (.gap 5 false true))])
        (.split8
          (.dom2 9216 12288 14400 11 9 [3840001, 6979866, 4608001, 1536001])
          (.dom2 9216 13824 16384 11 8 [3687433, 6875236, 4173569, 1062298])
          (.prove 9216 11264 14400 [(1, 3447459, (.gap 0 true true)), (2, 6850789, (.gap 1 true true)), (5, 3866788, (.gap 4 true true)), (6, 622406, (.gap 5 true true))])
          (.dom2 9216 12800 16384 11 9 [3830902, 6904669, 4485597, 1492705])
          .geom
          .geom
          .geom
          .geom)
        (.prove 10240 6144 12544 [(1, 3490512, (.gap 0 true true)), (2, 6557377, (.gap 1 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.split8
          (.prove 10240 10240 14400 [(1, 3447459, (.gap 0 true true)), (2, 6850789, (.gap 1 true true)), (5, 3866788, (.gap 4 true true)), (6, 622406, (.gap 5 true true))])
          (.dom2 10240 11776 16384 12 9 [3973613, 6917294, 4776873, 1920839])
          (.prove 11264 9216 13696 [(1, 3529411, (.gap 0 true true)), (2, 6832740, (.gap 1 true true)), (5, 4107041, (.gap 4 true true)), (6, 759358, (.gap 5 true true))])
          (.split8
            (.dom2 11264 11264 13536 13 9 [4017821, 6924421, 4908870, 2057514])
            (.dom2 11264 12032 14336 11 8 [3938083, 6873584, 4706279, 1814249])
            (.dom2 11776 10752 13024 13 9 [4089036, 6927869, 5041221, 2271229])
            (.dom2 11776 11520 13824 12 8 [4009005, 6881389, 4845846, 2027014])
            (.dom2 11264 12224 14528 12 9 [3882560, 6912547, 4641790, 1651593])
            (.dom2 11264 13024 15360 11 8 [3799536, 6861530, 4418940, 1398606])
            (.dom2 11776 11712 14016 12 9 [3954925, 6917097, 4787111, 1868759])
            (.dom2 11776 12512 14848 11 8 [3871176, 6870134, 4569835, 1613527]))
          (.dom2 10816 12032 14400 12 9 [3876830, 6982312, 4683494, 1646644])
          (.dom2 10816 13696 16384 11 8 [3705363, 6879929, 4213538, 1116087])
          (.prove 11264 11008 14400 [(1, 3447459, (.gap 0 true true)), (2, 6850789, (.gap 1 true true)), (5, 3866788, (.gap 4 true true)), (6, 622406, (.gap 5 true true))])
          (.dom2 11264 12672 16384 12 9 [3848811, 6906986, 4523245, 1546431]))
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.split8
        (.split8
          (.dom1 12288 5120 9344 12 11 [3655537, 7058824, 4499122, 1764706])
          (.dom1 12288 6656 11008 12 11 [3655537, 7058824, 4499122, 1764706])
          (.dom1 13312 6656 8320 10 10 [3501684, 7003368, 4158250, 1313132])
          (.dom1 13312 8320 9984 10 10 [3501684, 7003368, 4158250, 1313132])
          (.dom1 12288 6656 10816 12 10 [3758390, 7029877, 4563759, 1528999])
          (.dom1 12288 8320 12544 12 10 [3758390, 7029877, 4563759, 1528999])
          (.dom1 13312 5632 9984 11 10 [3607086, 7003368, 4235105, 1313132])
          (.dom1 13312 7296 11776 11 10 [3607086, 7003368, 4235105, 1313132]))
        (.split8
          (.dom1 12288 8192 12672 12 11 [3655537, 7058824, 4499122, 1764706])
          (.dom1 12288 9728 14336 12 11 [3655537, 7058824, 4499122, 1764706])
          (.dom1 13312 9984 11648 10 10 [3501684, 7003368, 4158250, 1313132])
          (.dom1 13312 11648 13312 10 10 [3501684, 7003368, 4158250, 1313132])
          (.dom1 12288 9984 14400 12 10 [3758390, 7029877, 4563759, 1528999])
          (.dom1 12288 11648 16384 12 10 [3758390, 7029877, 4563759, 1528999])
          (.dom1 13312 8960 13568 11 10 [3607086, 7003368, 4235105, 1313132])
          (.dom1 13312 10624 15360 11 10 [3607086, 7003368, 4235105, 1313132]))
        (.dom1 14336 7168 10752 10 9 [3456791, 6913581, 3888889, 864198])
        (.dom1 14336 10752 14336 10 9 [3456791, 6913581, 3888889, 864198])
        (.dom1 12544 7168 12544 12 9 [3866705, 6976020, 4560559, 1600114])
        (.dom1 12544 10752 16384 12 9 [3866705, 6976020, 4560559, 1600114])
        (.dom1 14336 5120 12544 10 9 [3615820, 6913581, 4011300, 864198])
        (.dom1 14336 8704 16384 10 9 [3615820, 6913581, 4011300, 864198]))))

theorem ok_p56 : checkProfile true [1, 2, 5, 6] tree_p56 = true := by rfl

def tree_p57 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 8333334, 6666667, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(1, 3490512, (.gap 0 true true)), (3, 8163265, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(1, 3163841, (.gap 0 true true)), (3, 8163265, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.dom1 9216 5760 6912 14 8 [3444977, 8827752, 6889953, 3014355])
          (.prove 8192 4608 8448 [(1, 3444976, (.gap 0 true false)), (3, 7566924, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(1, 3444976, (.gap 0 true false)), (3, 8120699, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(1, 3295194, (.gap 0 true false)), (3, 7034566, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(1, 3295194, (.gap 0 true false)), (3, 7662804, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(1, 3047619, (.gap 0 true false)), (3, 7272727, (.gap 2 true false)), (4, 6380952, (.gap 3 true false)), (6, 1342281, (.gap 5 true false))])
        (.dom1 10240 5120 7680 14 9 [3508772, 9210527, 7017544, 2631579])
        (.dom1 10240 7680 10240 14 9 [3508772, 9210527, 7017544, 2631579])
        (.prove 8192 5120 12544 [(1, 3490512, (.gap 0 true true)), (3, 7811764, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(1, 3163841, (.gap 0 true true)), (3, 8728552, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(1, 3354297, (.gap 0 true false)), (3, 7307692, (.gap 2 true false)), (4, 6813417, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(1, 3354297, (.gap 0 true false)), (3, 7955167, (.gap 2 true false)), (4, 6813417, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(1, 3534136, (.gap 0 true false)), (3, 8041836, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(1, 3534136, (.gap 0 true false)), (3, 8617657, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(1, 3534136, (.gap 0 true false)), (3, 8041836, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(1, 3534136, (.gap 0 true false)), (3, 8617657, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(1, 3378119, (.gap 0 true false)), (3, 7566924, (.gap 2 true false)), (4, 6833013, (.gap 3 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(1, 3378119, (.gap 0 true false)), (3, 8226868, (.gap 2 true false)), (4, 6833013, (.gap 3 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(1, 3200000, (.gap 0 true false)), (3, 7966804, (.gap 2 true false)), (4, 6560000, (.gap 3 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(1, 3529411, (.gap 0 true false)), (3, 8175182, (.gap 2 true false)), (4, 7058823, (.gap 3 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(1, 2926829, (.gap 0 false true)), (3, 8175182, (.gap 2 false true)), (4, 5853658, (.gap 3 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.prove 12288 4096 12544 [(1, 3221476, (.gap 0 true true)), (3, 7307692, (.gap 2 true true)), (4, 6510067, (.gap 3 true true)), (6, 864197, (.gap 5 true true))])
        (.prove 12288 7168 16384 [(1, 3163841, (.gap 0 true true)), (3, 8556149, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(1, 3456790, (.gap 0 true false)), (3, 8641425, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(1, 3456790, (.gap 0 true false)), (3, 9513860, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(1, 3456790, (.gap 0 false true)), (3, 8641425, (.gap 2 false true)), (4, 6913580, (.gap 3 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(1, 3163841, (.gap 0 true true)), (3, 7811764, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(1, 3163841, (.gap 0 true true)), (3, 9037227, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p57 : checkProfile true [1, 3, 4, 6] tree_p57 = true := by rfl

def tree_p58 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 8333334, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(1, 3490512, (.gap 0 true true)), (3, 8163265, (.gap 2 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(1, 3163841, (.gap 0 true true)), (3, 8163265, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.dom1 9216 5760 6912 14 8 [3444977, 8827752, 4952154, 3014355])
          (.prove 8192 4608 8448 [(1, 3444976, (.gap 0 true false)), (3, 7566924, (.gap 2 true false)), (5, 4952153, (.gap 4 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(1, 3444976, (.gap 0 true false)), (3, 8120699, (.gap 2 true false)), (5, 4952153, (.gap 4 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(1, 3295194, (.gap 0 true false)), (3, 7034566, (.gap 2 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(1, 3295194, (.gap 0 true false)), (3, 7662804, (.gap 2 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(1, 3047619, (.gap 0 true false)), (3, 7272727, (.gap 2 true false)), (5, 4476190, (.gap 4 true false)), (6, 1342281, (.gap 5 true false))])
        (.dom1 10240 5120 7680 14 9 [3508772, 9210527, 4824562, 2631579])
        (.dom1 10240 7680 10240 14 9 [3508772, 9210527, 4824562, 2631579])
        (.prove 8192 5120 12544 [(1, 3490512, (.gap 0 true true)), (3, 7811764, (.gap 2 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(1, 3163841, (.gap 0 true true)), (3, 8728552, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(1, 3354297, (.gap 0 true false)), (3, 7307692, (.gap 2 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(1, 3354297, (.gap 0 true false)), (3, 7955167, (.gap 2 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(1, 3534136, (.gap 0 true false)), (3, 8041836, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(1, 3534136, (.gap 0 true false)), (3, 8617657, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(1, 3534136, (.gap 0 true false)), (3, 8041836, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(1, 3534136, (.gap 0 true false)), (3, 8617657, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(1, 3378119, (.gap 0 true false)), (3, 7566924, (.gap 2 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(1, 3378119, (.gap 0 true false)), (3, 8226868, (.gap 2 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(1, 3200000, (.gap 0 true false)), (3, 7966804, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(1, 3529411, (.gap 0 true false)), (3, 8175182, (.gap 2 true false)), (5, 4411764, (.gap 4 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(1, 2926829, (.gap 0 false true)), (3, 8175182, (.gap 2 false true)), (5, 2926829, (.gap 4 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.split8
          (.prove 12288 5120 9344 [(1, 3374340, (.gap 0 true false)), (3, 7811764, (.gap 2 true false)), (5, 4059753, (.gap 4 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 11008 [(1, 3374340, (.gap 0 true false)), (3, 8477491, (.gap 2 true false)), (5, 4059753, (.gap 4 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 6656 8320 [(1, 3501683, (.gap 0 true false)), (3, 8456755, (.gap 2 true false)), (5, 4158249, (.gap 4 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 8320 9984 [(1, 3501683, (.gap 0 true false)), (3, 9029650, (.gap 2 true false)), (5, 4158249, (.gap 4 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 10816 [(1, 3501683, (.gap 0 true true)), (3, 8456755, (.gap 2 true true)), (5, 4158249, (.gap 4 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 12288 8320 12544 [(1, 3501683, (.gap 0 true true)), (3, 9029650, (.gap 2 true true)), (5, 4158249, (.gap 4 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 13312 5632 9984 [(1, 3349436, (.gap 0 true false)), (3, 8041836, (.gap 2 true false)), (5, 3800322, (.gap 4 true false)), (6, 864197, (.gap 5 true false))])
          (.prove 13312 7296 11776 [(1, 3349436, (.gap 0 true true)), (3, 8706840, (.gap 2 true true)), (5, 3800322, (.gap 4 true true)), (6, 864197, (.gap 5 true true))]))
        (.prove 12288 7168 16384 [(1, 3163841, (.gap 0 true true)), (3, 8556149, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(1, 3456790, (.gap 0 true false)), (3, 8641425, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(1, 3456790, (.gap 0 true false)), (3, 9513860, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(1, 3456790, (.gap 0 false true)), (3, 8641425, (.gap 2 false true)), (5, 3888888, (.gap 4 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(1, 3163841, (.gap 0 true true)), (3, 7811764, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(1, 3163841, (.gap 0 true true)), (3, 9037227, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p58 : checkProfile true [1, 3, 5, 6] tree_p58 = true := by rfl

def tree_p59 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 8 7 [3333334, 6666667, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(1, 3490512, (.gap 0 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.dom2 6400 9728 16384 16 9 [4250727, 7799917, 5291539, 2752180]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.dom1 8192 0 16384 13 7 [4137932, 7586207, 5517242, 3333334])
      .geom
      (.dom1 12288 6144 12288 10 6 [3529412, 7058824, 4411765, 1764706])
      .geom
      (.split8
        (.dom1 9216 8192 12544 14 8 [4202627, 7748593, 5384616, 2682927])
        (.dom1 9216 11264 16384 14 8 [4202627, 7748593, 5384616, 2682927])
        (.dom1 10240 6144 12544 13 8 [4057972, 7681160, 5144928, 2246377])
        (.dom1 10240 9216 16384 13 8 [4057972, 7681160, 5144928, 2246377])
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.dom1 12288 2048 16384 12 8 [3902440, 7560976, 4634147, 1764706])))

theorem ok_p59 : checkProfile true [1, 4, 5, 6] tree_p59 = true := by rfl

def tree_p60 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 8333334, 6666667, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(2, 6281975, (.gap 1 true false)), (3, 7566924, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(2, 6015767, (.gap 1 true false)), (3, 7034566, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(2, 6295012, (.gap 1 true false)), (3, 7662804, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(2, 6060606, (.gap 1 true false)), (3, 7272727, (.gap 2 true false)), (4, 6380952, (.gap 3 true false)), (6, 1342281, (.gap 5 true false))])
        (.prove 10240 5120 7680 [(2, 6373165, (.gap 1 true false)), (3, 7811764, (.gap 2 true false)), (4, 7017543, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(2, 6616805, (.gap 1 true false)), (3, 8728552, (.gap 2 true false)), (4, 7017543, (.gap 3 true false)), (6, 2246376, (.gap 5 true false))])
        (.prove 8192 5120 12544 [(2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(2, 6616805, (.gap 1 true true)), (3, 8728552, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 10240 3072 11264 [(2, 5867970, (.gap 1 true true)), (3, 6748166, (.gap 2 true true)), (4, 6528117, (.gap 3 true true)), (6, 1448516, (.gap 5 true true))])
        (.prove 10240 5632 14336 [(2, 6343937, (.gap 1 true false)), (3, 7966804, (.gap 2 true false)), (4, 6560000, (.gap 3 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(2, 6423357, (.gap 1 true false)), (3, 8175182, (.gap 2 true false)), (4, 7058823, (.gap 3 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(2, 6423357, (.gap 1 false true)), (3, 8175182, (.gap 2 false true)), (4, 5853658, (.gap 3 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.prove 12288 4096 12544 [(2, 6153846, (.gap 1 true true)), (3, 7307692, (.gap 2 true true)), (4, 6510067, (.gap 3 true true)), (6, 864197, (.gap 5 true true))])
        (.prove 12288 7168 16384 [(2, 6559714, (.gap 1 true true)), (3, 8556149, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(2, 6706586, (.gap 1 true false)), (3, 8641425, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(2, 6779661, (.gap 1 true false)), (3, 9513860, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(2, 6706586, (.gap 1 false true)), (3, 8641425, (.gap 2 false true)), (4, 6913580, (.gap 3 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(2, 6666666, (.gap 1 false true)), (3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(2, 6666666, (.gap 1 true true)), (3, 9037227, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p60 : checkProfile true [2, 3, 4, 6] tree_p60 = true := by rfl

def tree_p61 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 8333334, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (5, 4952153, (.gap 4 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(2, 6281975, (.gap 1 true false)), (3, 7566924, (.gap 2 true false)), (5, 4952153, (.gap 4 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (5, 4952153, (.gap 4 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(2, 6015767, (.gap 1 true false)), (3, 7034566, (.gap 2 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(2, 6295012, (.gap 1 true false)), (3, 7662804, (.gap 2 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(2, 6060606, (.gap 1 true false)), (3, 7272727, (.gap 2 true false)), (5, 4476190, (.gap 4 true false)), (6, 1342281, (.gap 5 true false))])
        (.prove 10240 5120 7680 [(2, 6373165, (.gap 1 true false)), (3, 7811764, (.gap 2 true false)), (5, 4824561, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(2, 6616805, (.gap 1 true false)), (3, 8728552, (.gap 2 true false)), (5, 4824561, (.gap 4 true false)), (6, 2246376, (.gap 5 true false))])
        (.prove 8192 5120 12544 [(2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(2, 6616805, (.gap 1 true true)), (3, 8728552, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(2, 6153846, (.gap 1 true false)), (3, 7307692, (.gap 2 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(2, 6422520, (.gap 1 true false)), (3, 7955167, (.gap 2 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(2, 6501922, (.gap 1 true false)), (3, 8041836, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(2, 6689825, (.gap 1 true false)), (3, 8617657, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(2, 6501922, (.gap 1 true false)), (3, 8041836, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(2, 6689825, (.gap 1 true false)), (3, 8617657, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(2, 6281975, (.gap 1 true false)), (3, 7566924, (.gap 2 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(2, 6536275, (.gap 1 true false)), (3, 8226868, (.gap 2 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(2, 6343937, (.gap 1 true false)), (3, 7966804, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(2, 6423357, (.gap 1 true false)), (3, 8175182, (.gap 2 true false)), (5, 4411764, (.gap 4 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(2, 6423357, (.gap 1 false true)), (3, 8175182, (.gap 2 false true)), (5, 2926829, (.gap 4 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.prove 12288 4096 12544 [(2, 6153846, (.gap 1 true true)), (3, 7307692, (.gap 2 true true)), (5, 3691275, (.gap 4 true true)), (6, 864197, (.gap 5 true true))])
        (.prove 12288 7168 16384 [(2, 6559714, (.gap 1 true true)), (3, 8556149, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(2, 6706586, (.gap 1 true false)), (3, 8641425, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(2, 6779661, (.gap 1 true false)), (3, 9513860, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(2, 6706586, (.gap 1 false true)), (3, 8641425, (.gap 2 false true)), (5, 3888888, (.gap 4 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(2, 6666666, (.gap 1 false true)), (3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(2, 6666666, (.gap 1 true true)), (3, 9037227, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p61 : checkProfile true [2, 3, 5, 6] tree_p61 = true := by rfl

def tree_p62 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 6666667, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(2, 6581237, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(2, 6581237, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(2, 6492423, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(2, 6281975, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (5, 4952153, (.gap 4 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(2, 6492423, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (5, 4952153, (.gap 4 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(2, 6015767, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(2, 6295012, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(2, 6060606, (.gap 1 true false)), (4, 6380952, (.gap 3 true false)), (5, 4476190, (.gap 4 true false)), (6, 1342281, (.gap 5 true false))])
        (.prove 10240 5120 7680 [(2, 6373165, (.gap 1 true false)), (4, 7017543, (.gap 3 true false)), (5, 4824561, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(2, 6616805, (.gap 1 true false)), (4, 7017543, (.gap 3 true false)), (5, 4824561, (.gap 4 true false)), (6, 2246376, (.gap 5 true false))])
        (.prove 8192 5120 12544 [(2, 6373165, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(2, 6616805, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 10240 3072 11264 [(2, 5867970, (.gap 1 true true)), (4, 6528117, (.gap 3 true true)), (5, 4160000, (.gap 4 true true)), (6, 1448516, (.gap 5 true true))])
        (.prove 10240 5632 14336 [(2, 6343937, (.gap 1 true false)), (4, 6560000, (.gap 3 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.dom1 12288 6144 12288 11 11 [7058824, 7058824, 4411765, 1764706])
      .geom
      (.split8
        (.prove 9216 8192 12544 [(2, 6821705, (.gap 1 false true)), (4, 6998068, (.gap 3 false true)), (5, 4325644, (.gap 4 false true)), (6, 1228070, (.gap 5 false true))])
        (.prove 9216 11264 16384 [(2, 6666666, (.gap 1 false true)), (4, 6327683, (.gap 3 false true)), (6, 0, (.gap 5 false true))])
        (.prove 10240 6144 12544 [(2, 6557377, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 10240 9216 16384 [(2, 6666666, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.split8
        (.prove 12288 4096 12544 [(2, 6153846, (.gap 1 true true)), (4, 6510067, (.gap 3 true true)), (5, 3691275, (.gap 4 true true)), (6, 864197, (.gap 5 true true))])
        (.prove 12288 7168 16384 [(2, 6559714, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.dom1 14336 7168 10752 10 9 [6913581, 6913581, 3888889, 864198])
        (.dom1 14336 10752 14336 10 9 [6913581, 6913581, 3888889, 864198])
        (.dom1 12544 7168 12544 12 9 [6976020, 7521005, 4560559, 1600114])
        (.dom1 12544 10752 16384 12 9 [6976020, 7521005, 4560559, 1600114])
        (.dom1 14336 5120 12544 11 9 [6913581, 7175142, 4011300, 864198])
        (.dom1 14336 8704 16384 11 9 [6913581, 7175142, 4011300, 864198]))))

theorem ok_p62 : checkProfile true [2, 4, 5, 6] tree_p62 = true := by rfl

def tree_p63 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [8333334, 6666667, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(3, 8163265, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(3, 8163265, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.dom1 9216 5760 6912 14 8 [8827752, 6889953, 4952154, 3014355])
          (.prove 8192 4608 8448 [(3, 7566924, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (5, 4952153, (.gap 4 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(3, 8120699, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (5, 4952153, (.gap 4 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(3, 7034566, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(3, 7662804, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(3, 7272727, (.gap 2 true false)), (4, 6380952, (.gap 3 true false)), (5, 4476190, (.gap 4 true false)), (6, 1342281, (.gap 5 true false))])
        (.dom1 10240 5120 7680 14 9 [9210527, 7017544, 4824562, 2631579])
        (.dom1 10240 7680 10240 14 9 [9210527, 7017544, 4824562, 2631579])
        (.prove 8192 5120 12544 [(3, 7811764, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(3, 8728552, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(3, 7307692, (.gap 2 true false)), (4, 6813417, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(3, 7955167, (.gap 2 true false)), (4, 6813417, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(3, 8041836, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(3, 8617657, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(3, 8041836, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (5, 4638554, (.gap 4 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(3, 8617657, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (5, 4638554, (.gap 4 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(3, 7566924, (.gap 2 true false)), (4, 6833013, (.gap 3 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(3, 8226868, (.gap 2 true false)), (4, 6833013, (.gap 3 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(3, 7966804, (.gap 2 true false)), (4, 6560000, (.gap 3 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(3, 8175182, (.gap 2 true false)), (4, 7058823, (.gap 3 true false)), (5, 4411764, (.gap 4 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(3, 8175182, (.gap 2 false true)), (4, 5853658, (.gap 3 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.split8
          (.prove 12288 5120 9344 [(3, 7811764, (.gap 2 true false)), (4, 6801405, (.gap 3 true false)), (5, 4059753, (.gap 4 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 11008 [(3, 8477491, (.gap 2 true false)), (4, 6801405, (.gap 3 true false)), (5, 4059753, (.gap 4 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 6656 8320 [(3, 8456755, (.gap 2 true false)), (4, 7003367, (.gap 3 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 13312 8320 9984 [(3, 9029650, (.gap 2 true false)), (4, 7003367, (.gap 3 true false)), (6, 1313131, (.gap 5 true false))])
          (.prove 12288 6656 10816 [(3, 8456755, (.gap 2 true true)), (4, 7003367, (.gap 3 true true)), (5, 4158249, (.gap 4 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 12288 8320 12544 [(3, 9029650, (.gap 2 true true)), (4, 7003367, (.gap 3 true true)), (5, 4158249, (.gap 4 true true)), (6, 1078904, (.gap 5 true true))])
          (.prove 13312 5632 9984 [(3, 8041836, (.gap 2 true false)), (4, 6731078, (.gap 3 true false)), (5, 3800322, (.gap 4 true false)), (6, 864197, (.gap 5 true false))])
          (.prove 13312 7296 11776 [(3, 8706840, (.gap 2 true true)), (4, 6731078, (.gap 3 true true)), (5, 3800322, (.gap 4 true true)), (6, 864197, (.gap 5 true true))]))
        (.prove 12288 7168 16384 [(3, 8556149, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(3, 8641425, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(3, 9513860, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(3, 8641425, (.gap 2 false true)), (4, 6913580, (.gap 3 false true)), (5, 3888888, (.gap 4 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(3, 7811764, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(3, 9037227, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p63 : checkProfile true [3, 4, 5, 6] tree_p63 = true := by rfl

def tree_p64 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 6666667, 8333334, 6666667, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(1, 3490512, (.gap 0 true true)), (2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(1, 3444976, (.gap 0 true false)), (2, 6281975, (.gap 1 true false)), (3, 7566924, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(1, 3295194, (.gap 0 true false)), (2, 6015767, (.gap 1 true false)), (3, 7034566, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(1, 3295194, (.gap 0 true false)), (2, 6295012, (.gap 1 true false)), (3, 7662804, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(1, 3047619, (.gap 0 true false)), (2, 6060606, (.gap 1 true false)), (3, 7272727, (.gap 2 true false)), (4, 6380952, (.gap 3 true false)), (6, 1342281, (.gap 5 true false))])
        (.prove 10240 5120 7680 [(1, 3508771, (.gap 0 true false)), (2, 6373165, (.gap 1 true false)), (3, 7811764, (.gap 2 true false)), (4, 7017543, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(1, 3508771, (.gap 0 true false)), (2, 6616805, (.gap 1 true false)), (3, 8728552, (.gap 2 true false)), (4, 7017543, (.gap 3 true false)), (6, 2246376, (.gap 5 true false))])
        (.prove 8192 5120 12544 [(1, 3490512, (.gap 0 true true)), (2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(2, 6616805, (.gap 1 true true)), (3, 8728552, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 10240 3072 11264 [(1, 3200000, (.gap 0 true true)), (2, 5867970, (.gap 1 true true)), (3, 6748166, (.gap 2 true true)), (4, 6528117, (.gap 3 true true)), (6, 1448516, (.gap 5 true true))])
        (.prove 10240 5632 14336 [(1, 3200000, (.gap 0 true false)), (2, 6343937, (.gap 1 true false)), (3, 7966804, (.gap 2 true false)), (4, 6560000, (.gap 3 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(1, 3529411, (.gap 0 true false)), (2, 6423357, (.gap 1 true false)), (3, 8175182, (.gap 2 true false)), (4, 7058823, (.gap 3 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(2, 6423357, (.gap 1 false true)), (3, 8175182, (.gap 2 false true)), (4, 5853658, (.gap 3 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.prove 12288 4096 12544 [(1, 3221476, (.gap 0 true true)), (2, 6153846, (.gap 1 true true)), (3, 7307692, (.gap 2 true true)), (4, 6510067, (.gap 3 true true)), (6, 864197, (.gap 5 true true))])
        (.prove 12288 7168 16384 [(2, 6559714, (.gap 1 true true)), (3, 8556149, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(1, 3456790, (.gap 0 true false)), (2, 6706586, (.gap 1 true false)), (3, 8641425, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(1, 3456790, (.gap 0 true false)), (2, 6779661, (.gap 1 true false)), (3, 9513860, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(1, 3456790, (.gap 0 false true)), (2, 6706586, (.gap 1 false true)), (3, 8641425, (.gap 2 false true)), (4, 6913580, (.gap 3 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(2, 6666666, (.gap 1 false true)), (3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(2, 6666666, (.gap 1 true true)), (3, 9037227, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p64 : checkProfile true [1, 2, 3, 4, 6] tree_p64 = true := by rfl

def tree_p65 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 6666667, 8333334, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(1, 3490512, (.gap 0 true true)), (2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (5, 4952153, (.gap 4 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(1, 3444976, (.gap 0 true false)), (2, 6281975, (.gap 1 true false)), (3, 7566924, (.gap 2 true false)), (5, 4952153, (.gap 4 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (5, 4952153, (.gap 4 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(1, 3295194, (.gap 0 true false)), (2, 6015767, (.gap 1 true false)), (3, 7034566, (.gap 2 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(1, 3295194, (.gap 0 true false)), (2, 6295012, (.gap 1 true false)), (3, 7662804, (.gap 2 true false)), (5, 4668192, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(1, 3047619, (.gap 0 true false)), (2, 6060606, (.gap 1 true false)), (3, 7272727, (.gap 2 true false)), (5, 4476190, (.gap 4 true false)), (6, 1342281, (.gap 5 true false))])
        (.prove 10240 5120 7680 [(1, 3508771, (.gap 0 true false)), (2, 6373165, (.gap 1 true false)), (3, 7811764, (.gap 2 true false)), (5, 4824561, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(1, 3508771, (.gap 0 true false)), (2, 6616805, (.gap 1 true false)), (3, 8728552, (.gap 2 true false)), (5, 4824561, (.gap 4 true false)), (6, 2246376, (.gap 5 true false))])
        (.prove 8192 5120 12544 [(1, 3490512, (.gap 0 true true)), (2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(2, 6616805, (.gap 1 true true)), (3, 8728552, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(1, 3354297, (.gap 0 true false)), (2, 6153846, (.gap 1 true false)), (3, 7307692, (.gap 2 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(1, 3354297, (.gap 0 true false)), (2, 6422520, (.gap 1 true false)), (3, 7955167, (.gap 2 true false)), (5, 4507337, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(1, 3534136, (.gap 0 true false)), (2, 6501922, (.gap 1 true false)), (3, 8041836, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(1, 3534136, (.gap 0 true false)), (2, 6689825, (.gap 1 true false)), (3, 8617657, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(1, 3534136, (.gap 0 true false)), (2, 6501922, (.gap 1 true false)), (3, 8041836, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(1, 3534136, (.gap 0 true false)), (2, 6689825, (.gap 1 true false)), (3, 8617657, (.gap 2 true false)), (5, 4638554, (.gap 4 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(1, 3378119, (.gap 0 true false)), (2, 6281975, (.gap 1 true false)), (3, 7566924, (.gap 2 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(1, 3378119, (.gap 0 true false)), (2, 6536275, (.gap 1 true false)), (3, 8226868, (.gap 2 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(1, 3200000, (.gap 0 true false)), (2, 6343937, (.gap 1 true false)), (3, 7966804, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(1, 3529411, (.gap 0 true false)), (2, 6423357, (.gap 1 true false)), (3, 8175182, (.gap 2 true false)), (5, 4411764, (.gap 4 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(2, 6423357, (.gap 1 false true)), (3, 8175182, (.gap 2 false true)), (5, 2926829, (.gap 4 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.prove 12288 4096 12544 [(1, 3221476, (.gap 0 true true)), (2, 6153846, (.gap 1 true true)), (3, 7307692, (.gap 2 true true)), (5, 3691275, (.gap 4 true true)), (6, 864197, (.gap 5 true true))])
        (.prove 12288 7168 16384 [(2, 6559714, (.gap 1 true true)), (3, 8556149, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(1, 3456790, (.gap 0 true false)), (2, 6706586, (.gap 1 true false)), (3, 8641425, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(1, 3456790, (.gap 0 true false)), (2, 6779661, (.gap 1 true false)), (3, 9513860, (.gap 2 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(1, 3456790, (.gap 0 false true)), (2, 6706586, (.gap 1 false true)), (3, 8641425, (.gap 2 false true)), (5, 3888888, (.gap 4 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(2, 6666666, (.gap 1 false true)), (3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(2, 6666666, (.gap 1 true true)), (3, 9037227, (.gap 2 true true)), (5, 3163841, (.gap 4 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p65 : checkProfile true [1, 2, 3, 5, 6] tree_p65 = true := by rfl

def tree_p66 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 6666667, 6666667, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(1, 3490512, (.gap 0 true true)), (2, 6581237, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(2, 6581237, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(1, 3444976, (.gap 0 true false)), (2, 6281975, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (5, 4952153, (.gap 4 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(1, 3444976, (.gap 0 true false)), (2, 6492423, (.gap 1 true false)), (4, 6889952, (.gap 3 true false)), (5, 4952153, (.gap 4 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(1, 3295194, (.gap 0 true false)), (2, 6015767, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(1, 3295194, (.gap 0 true false)), (2, 6295012, (.gap 1 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(1, 3047619, (.gap 0 true false)), (2, 6060606, (.gap 1 true false)), (4, 6380952, (.gap 3 true false)), (5, 4476190, (.gap 4 true false)), (6, 1342281, (.gap 5 true false))])
        (.prove 10240 5120 7680 [(1, 3508771, (.gap 0 true false)), (2, 6373165, (.gap 1 true false)), (4, 7017543, (.gap 3 true false)), (5, 4824561, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(1, 3508771, (.gap 0 true false)), (2, 6616805, (.gap 1 true false)), (4, 7017543, (.gap 3 true false)), (5, 4824561, (.gap 4 true false)), (6, 2246376, (.gap 5 true false))])
        (.prove 8192 5120 12544 [(1, 3490512, (.gap 0 true true)), (2, 6373165, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(2, 6616805, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 10240 3072 11264 [(1, 3200000, (.gap 0 true true)), (2, 5867970, (.gap 1 true true)), (4, 6528117, (.gap 3 true true)), (5, 4160000, (.gap 4 true true)), (6, 1448516, (.gap 5 true true))])
        (.prove 10240 5632 14336 [(1, 3200000, (.gap 0 true false)), (2, 6343937, (.gap 1 true false)), (4, 6560000, (.gap 3 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.dom1 12288 6144 12288 11 11 [3529412, 7058824, 7058824, 4411765, 1764706])
      .geom
      (.split8
        (.prove 9216 8192 12544 [(1, 3490512, (.gap 0 false true)), (2, 6821705, (.gap 1 false true)), (4, 6998068, (.gap 3 false true)), (5, 4325644, (.gap 4 false true)), (6, 1228070, (.gap 5 false true))])
        (.prove 9216 11264 16384 [(2, 6666666, (.gap 1 false true)), (4, 6327683, (.gap 3 false true)), (6, 0, (.gap 5 false true))])
        (.prove 10240 6144 12544 [(1, 3490512, (.gap 0 true true)), (2, 6557377, (.gap 1 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 10240 9216 16384 [(2, 6666666, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        .geom
        .geom
        .geom
        .geom)
      .geom
      (.split8
        (.prove 12288 4096 12544 [(1, 3221476, (.gap 0 true true)), (2, 6153846, (.gap 1 true true)), (4, 6510067, (.gap 3 true true)), (5, 3691275, (.gap 4 true true)), (6, 864197, (.gap 5 true true))])
        (.prove 12288 7168 16384 [(2, 6559714, (.gap 1 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.dom1 14336 7168 10752 10 9 [3456791, 6913581, 6913581, 3888889, 864198])
        (.dom1 14336 10752 14336 10 9 [3456791, 6913581, 6913581, 3888889, 864198])
        (.dom1 12544 7168 12544 12 9 [3866705, 6976020, 7521005, 4560559, 1600114])
        (.dom1 12544 10752 16384 12 9 [3866705, 6976020, 7521005, 4560559, 1600114])
        (.dom1 14336 5120 12544 11 9 [3615820, 6913581, 7175142, 4011300, 864198])
        (.dom1 14336 8704 16384 11 9 [3615820, 6913581, 7175142, 4011300, 864198]))))

theorem ok_p66 : checkProfile true [1, 2, 4, 5, 6] tree_p66 = true := by rfl

def tree_p67 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [3333334, 8333334, 6666667, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(1, 3490512, (.gap 0 true true)), (3, 8163265, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(1, 3163841, (.gap 0 true true)), (3, 8163265, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.dom1 9216 5760 6912 14 8 [3444977, 8827752, 6889953, 4952154, 3014355])
          (.prove 8192 4608 8448 [(1, 3444976, (.gap 0 true false)), (3, 7566924, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (5, 4952153, (.gap 4 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(1, 3444976, (.gap 0 true false)), (3, 8120699, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (5, 4952153, (.gap 4 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(1, 3295194, (.gap 0 true false)), (3, 7034566, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(1, 3295194, (.gap 0 true false)), (3, 7662804, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(1, 3047619, (.gap 0 true false)), (3, 7272727, (.gap 2 true false)), (4, 6380952, (.gap 3 true false)), (5, 4476190, (.gap 4 true false)), (6, 1342281, (.gap 5 true false))])
        (.dom1 10240 5120 7680 14 9 [3508772, 9210527, 7017544, 4824562, 2631579])
        (.dom1 10240 7680 10240 14 9 [3508772, 9210527, 7017544, 4824562, 2631579])
        (.prove 8192 5120 12544 [(1, 3490512, (.gap 0 true true)), (3, 7811764, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(1, 3163841, (.gap 0 true true)), (3, 8728552, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.split8
          (.prove 10240 4096 8064 [(1, 3354297, (.gap 0 true false)), (3, 7307692, (.gap 2 true false)), (4, 6813417, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5376 9472 [(1, 3354297, (.gap 0 true false)), (3, 7955167, (.gap 2 true false)), (4, 6813417, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 5632 7040 [(1, 3534136, (.gap 0 true false)), (3, 8041836, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 11264 7040 8448 [(1, 3534136, (.gap 0 true false)), (3, 8617657, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (6, 2208835, (.gap 5 true false))])
          (.prove 10240 5632 9728 [(1, 3534136, (.gap 0 true false)), (3, 8041836, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (5, 4638554, (.gap 4 true false)), (6, 1976967, (.gap 5 true false))])
          (.prove 10240 7040 11264 [(1, 3534136, (.gap 0 true false)), (3, 8617657, (.gap 2 true false)), (4, 7068273, (.gap 3 true false)), (5, 4638554, (.gap 4 true false)), (6, 1593406, (.gap 5 true false))])
          (.prove 11264 4608 8704 [(1, 3378119, (.gap 0 true false)), (3, 7566924, (.gap 2 true false)), (4, 6833013, (.gap 3 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))])
          (.prove 11264 6016 10240 [(1, 3378119, (.gap 0 true false)), (3, 8226868, (.gap 2 true false)), (4, 6833013, (.gap 3 true false)), (5, 4299424, (.gap 4 true false)), (6, 1764705, (.gap 5 true false))]))
        (.prove 10240 5632 14336 [(1, 3200000, (.gap 0 true false)), (3, 7966804, (.gap 2 true false)), (4, 6560000, (.gap 3 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(1, 3529411, (.gap 0 true false)), (3, 8175182, (.gap 2 true false)), (4, 7058823, (.gap 3 true false)), (5, 4411764, (.gap 4 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(1, 2926829, (.gap 0 false true)), (3, 8175182, (.gap 2 false true)), (4, 5853658, (.gap 3 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.prove 12288 4096 12544 [(1, 3221476, (.gap 0 true true)), (3, 7307692, (.gap 2 true true)), (4, 6510067, (.gap 3 true true)), (5, 3691275, (.gap 4 true true)), (6, 864197, (.gap 5 true true))])
        (.prove 12288 7168 16384 [(1, 3163841, (.gap 0 true true)), (3, 8556149, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(1, 3456790, (.gap 0 true false)), (3, 8641425, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(1, 3456790, (.gap 0 true false)), (3, 9513860, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(1, 3456790, (.gap 0 false true)), (3, 8641425, (.gap 2 false true)), (4, 6913580, (.gap 3 false true)), (5, 3888888, (.gap 4 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(1, 3163841, (.gap 0 true true)), (3, 7811764, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(1, 3163841, (.gap 0 true true)), (3, 9037227, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p67 : checkProfile true [1, 3, 4, 5, 6] tree_p67 = true := by rfl

def tree_p68 : CertTree :=
  (.split8
    .geom
    .geom
    .geom
    (.dom1 8192 0 8192 13 7 [6666667, 8333334, 6666667, 5000001, 3333334])
    .geom
    (.split8
      .geom
      .geom
      .geom
      (.split8
        .geom
        .geom
        .geom
        .geom
        .geom
        .geom
        (.prove 6400 7168 12544 [(2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 6400 9728 16384 [(2, 6581237, (.gap 1 true true)), (3, 8163265, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))
      .geom
      .geom
      .geom
      .geom)
    .geom
    (.split8
      .geom
      (.split8
        (.split8
          .geom
          .geom
          .geom
          (.prove 9216 5760 6912 [(2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (6, 3014354, (.gap 5 true false))])
          (.prove 8192 4608 8448 [(2, 6281975, (.gap 1 true false)), (3, 7566924, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (5, 4952153, (.gap 4 true false)), (6, 2647883, (.gap 5 true false))])
          (.prove 8192 5760 9728 [(2, 6492423, (.gap 1 true false)), (3, 8120699, (.gap 2 true false)), (4, 6889952, (.gap 3 true false)), (5, 4952153, (.gap 4 true false)), (6, 2285298, (.gap 5 true false))])
          (.prove 9216 3584 7424 [(2, 6015767, (.gap 1 true false)), (3, 7034566, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))])
          (.prove 9216 4736 8704 [(2, 6295012, (.gap 1 true false)), (3, 7662804, (.gap 2 true false)), (4, 6727688, (.gap 3 true false)), (6, 2631578, (.gap 5 true false))]))
        (.prove 8192 4096 12288 [(2, 6060606, (.gap 1 true false)), (3, 7272727, (.gap 2 true false)), (4, 6380952, (.gap 3 true false)), (5, 4476190, (.gap 4 true false)), (6, 1342281, (.gap 5 true false))])
        (.prove 10240 5120 7680 [(2, 6373165, (.gap 1 true false)), (3, 7811764, (.gap 2 true false)), (4, 7017543, (.gap 3 true false)), (5, 4824561, (.gap 4 true false)), (6, 2631578, (.gap 5 true false))])
        (.prove 10240 7680 10240 [(2, 6616805, (.gap 1 true false)), (3, 8728552, (.gap 2 true false)), (4, 7017543, (.gap 3 true false)), (5, 4824561, (.gap 4 true false)), (6, 2246376, (.gap 5 true false))])
        (.prove 8192 5120 12544 [(2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (4, 6998068, (.gap 3 true true)), (5, 4325644, (.gap 4 true true)), (6, 1228070, (.gap 5 true true))])
        (.prove 8192 7680 16384 [(2, 6616805, (.gap 1 true true)), (3, 8728552, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 10240 3072 11264 [(2, 5867970, (.gap 1 true true)), (3, 6748166, (.gap 2 true true)), (4, 6528117, (.gap 3 true true)), (5, 4160000, (.gap 4 true true)), (6, 1448516, (.gap 5 true true))])
        (.prove 10240 5632 14336 [(2, 6343937, (.gap 1 true false)), (3, 7966804, (.gap 2 true false)), (4, 6560000, (.gap 3 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))]))
      .geom
      (.prove 12288 6144 12288 [(2, 6423357, (.gap 1 true false)), (3, 8175182, (.gap 2 true false)), (4, 7058823, (.gap 3 true false)), (5, 4411764, (.gap 4 true false)), (6, 882352, (.gap 5 true false))])
      .geom
      (.prove 9216 6144 16384 [(2, 6423357, (.gap 1 false true)), (3, 8175182, (.gap 2 false true)), (4, 5853658, (.gap 3 false true)), (6, 0, (.gap 5 false true))])
      .geom
      (.split8
        (.prove 12288 4096 12544 [(2, 6153846, (.gap 1 true true)), (3, 7307692, (.gap 2 true true)), (4, 6510067, (.gap 3 true true)), (5, 3691275, (.gap 4 true true)), (6, 864197, (.gap 5 true true))])
        (.prove 12288 7168 16384 [(2, 6559714, (.gap 1 true true)), (3, 8556149, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 7168 10752 [(2, 6706586, (.gap 1 true false)), (3, 8641425, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (6, 864197, (.gap 5 true false))])
        (.prove 14336 10752 14336 [(2, 6779661, (.gap 1 true false)), (3, 9513860, (.gap 2 true false)), (4, 6913580, (.gap 3 true false)), (5, 3888888, (.gap 4 true false)), (6, 432098, (.gap 5 true false))])
        (.prove 12544 7168 12544 [(2, 6706586, (.gap 1 false true)), (3, 8641425, (.gap 2 false true)), (4, 6913580, (.gap 3 false true)), (5, 3888888, (.gap 4 false true)), (6, 432098, (.gap 5 false true))])
        (.prove 12544 10752 16384 [(2, 6666666, (.gap 1 false true)), (3, 9513860, (.gap 2 false true)), (6, 0, (.gap 5 false true))])
        (.prove 14336 5120 12544 [(2, 6373165, (.gap 1 true true)), (3, 7811764, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))])
        (.prove 14336 8704 16384 [(2, 6666666, (.gap 1 true true)), (3, 9037227, (.gap 2 true true)), (4, 6327683, (.gap 3 true true)), (6, 0, (.gap 5 true true))]))))

theorem ok_p68 : checkProfile true [2, 3, 4, 5, 6] tree_p68 = true := by rfl

theorem six_check_of_profile {two : Bool} {G : List Nat} {u : Fin 9 → ℝ}
    (hmem : (two, G) ∈ profiles) (hhyp : SixHypothesis two G u) : SixGoal u := by
  simp only [profiles, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p00 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p01 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p02 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p03 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p04 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p05 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p06 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p07 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p08 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p09 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p10 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p11 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p12 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p13 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p14 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p15 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p16 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p17 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p18 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p19 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p20 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p21 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p22 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p23 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p24 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p25 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p26 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p27 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p28 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p29 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p30 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p31 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p32 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p33 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p34 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p35 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p36 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p37 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p38 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p39 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p40 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p41 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p42 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p43 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p44 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p45 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p46 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p47 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p48 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p49 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p50 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p51 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p52 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p53 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p54 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p55 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p56 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p57 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p58 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p59 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p60 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p61 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p62 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p63 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p64 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p65 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p66 hhyp
  rcases hmem with h | hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p67 hhyp
  have h := hmem
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact checkProfile_sound ok_p68 hhyp

#print axioms six_check_of_profile
end Qutrit.FirstSix.Cert
