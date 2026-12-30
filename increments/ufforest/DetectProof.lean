import DetectDefs
namespace ForestWords.Four
set_option maxHeartbeats 1500000 in
lemma probeFacts (x : Vec) : scaled x = predict (compact x) := by
  funext i
  fin_cases i
  · change (x 13*x 13-x 12*0) =
      (x 13)^2
    ring
  · change ((x 7+x 13)*(x 9+x 13)-(x 2+x 12)*(x 13+0))-(x 7*x 9-x 2*x 13)-(x 13*x 13-x 12*0) =
      -(x 13)*(x 12-x 7-x 9)
    ring
  · change ((x 8+x 13)*(x 10+x 13)-(x 5+x 12)*(x 13+0))-(x 8*x 10-x 5*x 13)-(x 13*x 13-x 12*0) =
      (x 13)*((x 8-x 7)+(x 10-x 9)-(x 12-x 7-x 9))
    ring
  · change ((x 8+x 13)*(x 9+x 13)-(x 3+(x 7+x 8+x 9+x 10-x 11-x 12-x 13))*(x 13+0))-(x 8*x 9-x 3*x 13)-(x 13*x 13-(x 7+x 8+x 9+x 10-x 11-x 12-x 13)*0) =
      (x 13)*((x 11)+(x 12-x 7-x 9)+(x 13)-(x 10-x 9))
    ring
  · change ((x 7+x 13)*(x 10+x 13)-(x 4+(x 7+x 8+x 9+x 10-x 11-x 12-x 13))*(x 13+0))-(x 7*x 10-x 4*x 13)-(x 13*x 13-(x 7+x 8+x 9+x 10-x 11-x 12-x 13)*0) =
      (x 13)*((x 11)+(x 12-x 7-x 9)+(x 13)-(x 8-x 7))
    ring
  · change (x 7*x 9-x 2*x 13) =
      -(x 13*x 2-x 7*x 9)
    ring
  · change (x 8*x 9-x 3*x 13) =
      -(x 13*x 3-x 9*x 8)
    ring
  · change (x 7*x 10-x 4*x 13) =
      -(x 13*x 4-x 7*x 10)
    ring
  · change (x 8*x 10-x 5*x 13) =
      (x 8-x 7)*(x 10-x 9)-(x 13*x 5-x 9*x 8-x 7*x 10+x 7*x 9)
    ring
  · change (((x 1+x 7)+(x 8+x 13))*((x 6+x 9)+(x 9+0))-((x 0+x 2)+(x 3+x 9))*((x 11+x 13)+(x 13+0)))-((x 1+x 7)*(x 6+x 9)-(x 0+x 2)*(x 11+x 13))-((x 1+x 8)*(x 6+x 9)-(x 0+x 3)*(x 11+x 13))+(x 1*x 6-x 0*x 11) =
      (x 13*x 6-x 9*x 11)-(x 13*x 2-x 7*x 9)-(x 13*x 3-x 9*x 8)
    ring
  · change (((x 1+x 7)+(x 7+0))*((x 6+x 9)+(x 10+x 13))-((x 0+x 2)+(x 4+x 7))*((x 11+x 13)+(x 13+0)))-((x 1+x 7)*(x 6+x 9)-(x 0+x 2)*(x 11+x 13))-((x 1+x 7)*(x 6+x 10)-(x 0+x 4)*(x 11+x 13))+(x 1*x 6-x 0*x 11) =
      (x 13*x 1-x 7*x 11)-(x 13*x 2-x 7*x 9)-(x 13*x 4-x 7*x 10)
    ring
  · change x 13*(((x 1+x 7)*(x 6+x 9)-(x 0+x 2)*(x 11+x 13))-(x 1*x 6-x 0*x 11)-(x 7*x 9-x 2*x 13)) =
      -(x 13^2*x 0-x 13*x 9*x 1-x 13*x 7*x 6+x 7*x 9*x 11)-(x 11)*(x 13*x 2-x 7*x 9)
    ring
set_option maxHeartbeats 1500000 in
lemma normalFacts (x : Vec) : normal x = expand (compact x) := by
  funext i
  fin_cases i
  · change x 13^2*x 0-x 13*x 9*x 1-x 13*x 7*x 6+x 7*x 9*x 11 =
      (x 13^2*x 0-x 13*x 9*x 1-x 13*x 7*x 6+x 7*x 9*x 11)
    ring
  · change x 13^2*x 1-x 13*x 9*0-x 13*x 7*x 11+x 7*x 9*0 =
      (x 13)*(x 13*x 1-x 7*x 11)
    ring
  · change x 13^2*x 2-x 13*x 9*x 7-x 13*x 7*x 9+x 7*x 9*x 13 =
      (x 13)*(x 13*x 2-x 7*x 9)
    ring
  · change x 13^2*x 3-x 13*x 9*x 8-x 13*x 7*x 9+x 7*x 9*x 13 =
      (x 13)*(x 13*x 3-x 9*x 8)
    ring
  · change x 13^2*x 4-x 13*x 9*x 7-x 13*x 7*x 10+x 7*x 9*x 13 =
      (x 13)*(x 13*x 4-x 7*x 10)
    ring
  · change x 13^2*x 5-x 13*x 9*x 8-x 13*x 7*x 10+x 7*x 9*x 13 =
      (x 13)*(x 13*x 5-x 9*x 8-x 7*x 10+x 7*x 9)
    ring
  · change x 13^2*x 6-x 13*x 9*x 11-x 13*x 7*0+x 7*x 9*0 =
      (x 13)*(x 13*x 6-x 9*x 11)
    ring
  · change x 13^2*x 7-x 13*x 9*0-x 13*x 7*x 13+x 7*x 9*0 =
      0
    ring
  · change x 13^2*x 8-x 13*x 9*0-x 13*x 7*x 13+x 7*x 9*0 =
      (x 13)^2*(x 8-x 7)
    ring
  · change x 13^2*x 9-x 13*x 9*x 13-x 13*x 7*0+x 7*x 9*0 =
      0
    ring
  · change x 13^2*x 10-x 13*x 9*x 13-x 13*x 7*0+x 7*x 9*0 =
      (x 13)^2*(x 10-x 9)
    ring
  · change x 13^2*x 11-x 13*x 9*0-x 13*x 7*0+x 7*x 9*0 =
      (x 13)^2*(x 11)
    ring
  · change x 13^2*x 12-x 13*x 9*x 13-x 13*x 7*x 13+x 7*x 9*0 =
      (x 13)^2*(x 12-x 7-x 9)
    ring
  · change x 13^2*x 13-x 13*x 9*0-x 13*x 7*0+x 7*x 9*0 =
      (x 13)^3
    ring

end ForestWords.Four
