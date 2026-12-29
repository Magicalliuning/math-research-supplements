import ChartFrame
namespace V13.Shell

theorem tail46 : Bound 3 (155230141/268000000) (701/1608) (316151/1184292) := by
  have h1 : Bound 1 (1473/2804) (1/2) (701/5892) :=
    transfer (1473/701) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (1032573/1804000) (701/1804) (491401/2657292) :=
    transfer (1473/1000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (155230141/268000000) (701/1608) (316151/1184292) :=
    transfer (1032573/1000000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h3

def test46 (b r : ℝ) := 1/3 ≤ (155230141/268000000)*r - (701/1608)*b + (316151/1184292)

theorem tail51 : Bound 3 (212254833/374000000) (687/1496) (300219/1057672) := by
  have h1 : Bound 1 (707/1374) (1/2) (687/5656) :=
    transfer (1414/687) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (485709/874000) (687/1748) (471969/2471672) :=
    transfer (707/500) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (212254833/374000000) (687/1496) (300219/1057672) :=
    transfer (485709/500000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h3

def test51 (b r : ℝ) := 1/3 ≤ (212254833/374000000)*r - (687/1496)*b + (300219/1057672)

theorem tail56 : Bound 3 (386878761/692000000) (673/1384) (31631/104492) := by
  have h1 : Bound 1 (1359/2692) (1/2) (673/5436) :=
    transfer (1359/673) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (101623/188000) (673/1692) (452929/2299428) :=
    transfer (1359/1000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (386878761/692000000) (673/1384) (31631/104492) :=
    transfer (914607/1000000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h3

def test56 (b r : ℝ) := 1/3 ≤ (386878761/692000000)*r - (673/1384)*b + (31631/104492)

theorem tail84 : Bound 3 (23201631/41200000) (603/824) (212859/449080) := by
  have h1 : Bound 1 (545/1206) (1/2) (603/4360) :=
    transfer (1090/603) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (65727/141200) (603/1412) (363609/1539080) :=
    transfer (109/100) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (23201631/41200000) (603/824) (212859/449080) :=
    transfer (65727/100000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact @h3

def test84 (b r : ℝ) := 1/3 ≤ (23201631/41200000)*r - (603/824)*b + (212859/449080)

end V13.Shell
