import Cases0
import Cases1
import Cases2
import Cases3
import Cases4
import Cases5
import Cases6
import Cases7
import Cases8
import Cases9
import Cases10
import Cases11
import Cases12
import Cases13
namespace Words6
set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

theorem node0 : walk (pool.drop 21) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) leaf8 leaf9
theorem node1 : walk (pool.drop 20) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) (by decide +kernel) node0
theorem node2 : walk (pool.drop 19) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) (by decide +kernel) node1
theorem node3 : walk (pool.drop 18) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) (by decide +kernel) node2
theorem node4 : walk (pool.drop 17) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) (by decide +kernel) node3
theorem node5 : walk (pool.drop 16) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) (by decide +kernel) node4
theorem node6 : walk (pool.drop 15) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) leaf7 node5
theorem node7 : walk (pool.drop 14) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) (by decide +kernel) node6
theorem node8 : walk (pool.drop 13) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) (by decide +kernel) node7
theorem node9 : walk (pool.drop 12) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) (by decide +kernel) node8
theorem node10 : walk (pool.drop 11) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) leaf6 node9
theorem node11 : walk (pool.drop 10) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  both ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) leaf5 node10
theorem node12 : walk (pool.drop 9) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  both ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) leaf4 node11
theorem node13 : walk (pool.drop 8) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  both ⟨57,3,28732,tab5 57⟩ (pool.drop 9) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) leaf3 node12
theorem node14 : walk (pool.drop 7) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  both ⟨58,32,29122,tab5 58⟩ (pool.drop 8) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) leaf2 node13
theorem node15 : walk (pool.drop 6) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  both ⟨60,0,32257,tab5 60⟩ (pool.drop 7) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) leaf1 node14
theorem node16 : walk (pool.drop 5) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  skip ⟨31,26896,5871,tab5 31⟩ (pool.drop 6) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) (by decide +kernel) node15
theorem node17 : walk (pool.drop 4) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  skip ⟨47,5256,11127,tab5 47⟩ (pool.drop 5) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) (by decide +kernel) node16
theorem node18 : walk (pool.drop 3) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) :=
  both ⟨55,580,19899,tab5 55⟩ (pool.drop 4) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 59) leaf0 node17
theorem node19 : walk (pool.drop 7) 4 32256 (((full &&& tab5 62) &&& tab5 61) &&& tab5 60) :=
  both ⟨58,32,29122,tab5 58⟩ (pool.drop 8) 3 32256 (((full &&& tab5 62) &&& tab5 61) &&& tab5 60) leaf10 leaf11
theorem node20 : walk (pool.drop 21) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) leaf17 leaf18
theorem node21 : walk (pool.drop 20) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) (by decide +kernel) node20
theorem node22 : walk (pool.drop 19) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) (by decide +kernel) node21
theorem node23 : walk (pool.drop 18) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) (by decide +kernel) node22
theorem node24 : walk (pool.drop 17) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) (by decide +kernel) node23
theorem node25 : walk (pool.drop 16) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) (by decide +kernel) node24
theorem node26 : walk (pool.drop 15) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) leaf16 node25
theorem node27 : walk (pool.drop 14) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) (by decide +kernel) node26
theorem node28 : walk (pool.drop 13) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) (by decide +kernel) node27
theorem node29 : walk (pool.drop 12) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) (by decide +kernel) node28
theorem node30 : walk (pool.drop 11) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) leaf15 node29
theorem node31 : walk (pool.drop 10) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  both ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) leaf14 node30
theorem node32 : walk (pool.drop 9) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  both ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) leaf13 node31
theorem node33 : walk (pool.drop 8) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) :=
  both ⟨57,3,28732,tab5 57⟩ (pool.drop 9) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 58) leaf12 node32
theorem node34 : walk (pool.drop 21) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) leaf23 leaf24
theorem node35 : walk (pool.drop 20) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) (by decide +kernel) node34
theorem node36 : walk (pool.drop 19) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) (by decide +kernel) node35
theorem node37 : walk (pool.drop 18) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) (by decide +kernel) node36
theorem node38 : walk (pool.drop 17) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) (by decide +kernel) node37
theorem node39 : walk (pool.drop 16) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) (by decide +kernel) node38
theorem node40 : walk (pool.drop 15) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) leaf22 node39
theorem node41 : walk (pool.drop 14) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) (by decide +kernel) node40
theorem node42 : walk (pool.drop 13) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) (by decide +kernel) node41
theorem node43 : walk (pool.drop 12) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) (by decide +kernel) node42
theorem node44 : walk (pool.drop 11) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) leaf21 node43
theorem node45 : walk (pool.drop 10) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  both ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) leaf20 node44
theorem node46 : walk (pool.drop 9) 4 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) :=
  both ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 3 28672 (((full &&& tab5 62) &&& tab5 61) &&& tab5 57) leaf19 node45
theorem node47 : walk (pool.drop 23) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) leaf30 leaf31
theorem node48 : walk (pool.drop 22) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  skip ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) (by decide +kernel) node47
theorem node49 : walk (pool.drop 21) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) leaf29 node48
theorem node50 : walk (pool.drop 20) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  both ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) leaf28 node49
theorem node51 : walk (pool.drop 19) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) (by decide +kernel) node50
theorem node52 : walk (pool.drop 18) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) (by decide +kernel) node51
theorem node53 : walk (pool.drop 17) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) (by decide +kernel) node52
theorem node54 : walk (pool.drop 16) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) (by decide +kernel) node53
theorem node55 : walk (pool.drop 15) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  skip ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) (by decide +kernel) node54
theorem node56 : walk (pool.drop 14) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  both ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) leaf27 node55
theorem node57 : walk (pool.drop 13) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  both ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) leaf26 node56
theorem node58 : walk (pool.drop 12) 4 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) :=
  both ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 16896 (((full &&& tab5 62) &&& tab5 61) &&& tab5 51) leaf25 node57
theorem node59 : walk (pool.drop 24) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 4 32256 ((full &&& tab5 62) &&& tab5 61) leaf34 leaf35
theorem node60 : walk (pool.drop 23) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 4 32256 ((full &&& tab5 62) &&& tab5 61) leaf33 node59
theorem node61 : walk (pool.drop 22) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node60
theorem node62 : walk (pool.drop 21) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 4 32256 ((full &&& tab5 62) &&& tab5 61) leaf32 node61
theorem node63 : walk (pool.drop 20) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node62
theorem node64 : walk (pool.drop 19) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node63
theorem node65 : walk (pool.drop 18) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node64
theorem node66 : walk (pool.drop 17) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node65
theorem node67 : walk (pool.drop 16) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node66
theorem node68 : walk (pool.drop 15) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node67
theorem node69 : walk (pool.drop 14) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node68
theorem node70 : walk (pool.drop 13) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node69
theorem node71 : walk (pool.drop 12) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node70
theorem node72 : walk (pool.drop 11) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 4 32256 ((full &&& tab5 62) &&& tab5 61) node58 node71
theorem node73 : walk (pool.drop 10) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node72
theorem node74 : walk (pool.drop 9) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node73
theorem node75 : walk (pool.drop 8) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  both ⟨57,3,28732,tab5 57⟩ (pool.drop 9) 4 32256 ((full &&& tab5 62) &&& tab5 61) node46 node74
theorem node76 : walk (pool.drop 7) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  both ⟨58,32,29122,tab5 58⟩ (pool.drop 8) 4 32256 ((full &&& tab5 62) &&& tab5 61) node33 node75
theorem node77 : walk (pool.drop 6) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  both ⟨60,0,32257,tab5 60⟩ (pool.drop 7) 4 32256 ((full &&& tab5 62) &&& tab5 61) node19 node76
theorem node78 : walk (pool.drop 5) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨31,26896,5871,tab5 31⟩ (pool.drop 6) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node77
theorem node79 : walk (pool.drop 4) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨47,5256,11127,tab5 47⟩ (pool.drop 5) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node78
theorem node80 : walk (pool.drop 3) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  skip ⟨55,580,19899,tab5 55⟩ (pool.drop 4) 4 32256 ((full &&& tab5 62) &&& tab5 61) (by decide +kernel) node79
theorem node81 : walk (pool.drop 2) 5 32256 ((full &&& tab5 62) &&& tab5 61) :=
  both ⟨59,34,29149,tab5 59⟩ (pool.drop 3) 4 32256 ((full &&& tab5 62) &&& tab5 61) node18 node80
theorem node82 : walk (pool.drop 21) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) leaf41 leaf42
theorem node83 : walk (pool.drop 20) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) (by decide +kernel) node82
theorem node84 : walk (pool.drop 19) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) (by decide +kernel) node83
theorem node85 : walk (pool.drop 18) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) (by decide +kernel) node84
theorem node86 : walk (pool.drop 17) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) (by decide +kernel) node85
theorem node87 : walk (pool.drop 16) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) (by decide +kernel) node86
theorem node88 : walk (pool.drop 15) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) leaf40 node87
theorem node89 : walk (pool.drop 14) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) (by decide +kernel) node88
theorem node90 : walk (pool.drop 13) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) (by decide +kernel) node89
theorem node91 : walk (pool.drop 12) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) (by decide +kernel) node90
theorem node92 : walk (pool.drop 11) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) leaf39 node91
theorem node93 : walk (pool.drop 10) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  both ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) leaf38 node92
theorem node94 : walk (pool.drop 9) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  both ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) leaf37 node93
theorem node95 : walk (pool.drop 8) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) :=
  both ⟨57,3,28732,tab5 57⟩ (pool.drop 9) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 58) leaf36 node94
theorem node96 : walk (pool.drop 21) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) leaf47 leaf48
theorem node97 : walk (pool.drop 20) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) (by decide +kernel) node96
theorem node98 : walk (pool.drop 19) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) (by decide +kernel) node97
theorem node99 : walk (pool.drop 18) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) (by decide +kernel) node98
theorem node100 : walk (pool.drop 17) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) (by decide +kernel) node99
theorem node101 : walk (pool.drop 16) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) (by decide +kernel) node100
theorem node102 : walk (pool.drop 15) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) leaf46 node101
theorem node103 : walk (pool.drop 14) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) (by decide +kernel) node102
theorem node104 : walk (pool.drop 13) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) (by decide +kernel) node103
theorem node105 : walk (pool.drop 12) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) (by decide +kernel) node104
theorem node106 : walk (pool.drop 11) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) leaf45 node105
theorem node107 : walk (pool.drop 10) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  both ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) leaf44 node106
theorem node108 : walk (pool.drop 9) 4 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) :=
  both ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 3 28672 (((full &&& tab5 62) &&& tab5 60) &&& tab5 57) leaf43 node107
theorem node109 : walk (pool.drop 23) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) leaf54 leaf55
theorem node110 : walk (pool.drop 22) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  skip ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) (by decide +kernel) node109
theorem node111 : walk (pool.drop 21) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) leaf53 node110
theorem node112 : walk (pool.drop 20) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  both ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) leaf52 node111
theorem node113 : walk (pool.drop 19) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) (by decide +kernel) node112
theorem node114 : walk (pool.drop 18) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) (by decide +kernel) node113
theorem node115 : walk (pool.drop 17) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) (by decide +kernel) node114
theorem node116 : walk (pool.drop 16) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) (by decide +kernel) node115
theorem node117 : walk (pool.drop 15) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  skip ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) (by decide +kernel) node116
theorem node118 : walk (pool.drop 14) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  both ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) leaf51 node117
theorem node119 : walk (pool.drop 13) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  both ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) leaf50 node118
theorem node120 : walk (pool.drop 12) 4 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) :=
  both ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 16896 (((full &&& tab5 62) &&& tab5 60) &&& tab5 51) leaf49 node119
theorem node121 : walk (pool.drop 24) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 4 32256 ((full &&& tab5 62) &&& tab5 60) leaf58 leaf59
theorem node122 : walk (pool.drop 23) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 4 32256 ((full &&& tab5 62) &&& tab5 60) leaf57 node121
theorem node123 : walk (pool.drop 22) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node122
theorem node124 : walk (pool.drop 21) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 4 32256 ((full &&& tab5 62) &&& tab5 60) leaf56 node123
theorem node125 : walk (pool.drop 20) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node124
theorem node126 : walk (pool.drop 19) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node125
theorem node127 : walk (pool.drop 18) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node126
theorem node128 : walk (pool.drop 17) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node127
theorem node129 : walk (pool.drop 16) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node128
theorem node130 : walk (pool.drop 15) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node129
theorem node131 : walk (pool.drop 14) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node130
theorem node132 : walk (pool.drop 13) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node131
theorem node133 : walk (pool.drop 12) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node132
theorem node134 : walk (pool.drop 11) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 4 32256 ((full &&& tab5 62) &&& tab5 60) node120 node133
theorem node135 : walk (pool.drop 10) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node134
theorem node136 : walk (pool.drop 9) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  skip ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 4 32256 ((full &&& tab5 62) &&& tab5 60) (by decide +kernel) node135
theorem node137 : walk (pool.drop 8) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  both ⟨57,3,28732,tab5 57⟩ (pool.drop 9) 4 32256 ((full &&& tab5 62) &&& tab5 60) node108 node136
theorem node138 : walk (pool.drop 7) 5 32256 ((full &&& tab5 62) &&& tab5 60) :=
  both ⟨58,32,29122,tab5 58⟩ (pool.drop 8) 4 32256 ((full &&& tab5 62) &&& tab5 60) node95 node137
theorem node139 : walk (pool.drop 22) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) leaf66 leaf67
theorem node140 : walk (pool.drop 21) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) leaf65 node139
theorem node141 : walk (pool.drop 20) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  both ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) leaf64 node140
theorem node142 : walk (pool.drop 19) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) (by decide +kernel) node141
theorem node143 : walk (pool.drop 18) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) (by decide +kernel) node142
theorem node144 : walk (pool.drop 17) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) (by decide +kernel) node143
theorem node145 : walk (pool.drop 16) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) (by decide +kernel) node144
theorem node146 : walk (pool.drop 15) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) leaf63 node145
theorem node147 : walk (pool.drop 14) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) (by decide +kernel) node146
theorem node148 : walk (pool.drop 13) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  both ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) leaf62 node147
theorem node149 : walk (pool.drop 12) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  both ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) leaf61 node148
theorem node150 : walk (pool.drop 11) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  skip ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) (by decide +kernel) node149
theorem node151 : walk (pool.drop 10) 4 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) :=
  both ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 3 16416 (((full &&& tab5 62) &&& tab5 57) &&& tab5 54) leaf60 node150
theorem node152 : walk (pool.drop 26) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf79 leaf80
theorem node153 : walk (pool.drop 25) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf78 node152
theorem node154 : walk (pool.drop 24) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf77 node153
theorem node155 : walk (pool.drop 23) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf76 node154
theorem node156 : walk (pool.drop 22) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf75 node155
theorem node157 : walk (pool.drop 21) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf74 node156
theorem node158 : walk (pool.drop 20) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf73 node157
theorem node159 : walk (pool.drop 19) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) (by decide +kernel) node158
theorem node160 : walk (pool.drop 18) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) (by decide +kernel) node159
theorem node161 : walk (pool.drop 17) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) (by decide +kernel) node160
theorem node162 : walk (pool.drop 16) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) (by decide +kernel) node161
theorem node163 : walk (pool.drop 15) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf72 node162
theorem node164 : walk (pool.drop 14) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf71 node163
theorem node165 : walk (pool.drop 13) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf70 node164
theorem node166 : walk (pool.drop 12) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf69 node165
theorem node167 : walk (pool.drop 11) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 53) leaf68 node166
theorem node168 : walk (pool.drop 21) 4 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) leaf84 leaf85
theorem node169 : walk (pool.drop 20) 4 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) (by decide +kernel) node168
theorem node170 : walk (pool.drop 19) 4 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) :=
  both ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) leaf83 node169
theorem node171 : walk (pool.drop 18) 4 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) (by decide +kernel) node170
theorem node172 : walk (pool.drop 17) 4 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) :=
  both ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) leaf82 node171
theorem node173 : walk (pool.drop 16) 4 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) :=
  both ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 4128 (((full &&& tab5 62) &&& tab5 57) &&& tab5 39) leaf81 node172
theorem node174 : walk (pool.drop 26) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 52) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 52) leaf90 leaf91
theorem node175 : walk (pool.drop 25) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 52) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 52) leaf89 node174
theorem node176 : walk (pool.drop 24) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 52) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 52) leaf88 node175
theorem node177 : walk (pool.drop 23) 4 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 52) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 16384 (((full &&& tab5 62) &&& tab5 57) &&& tab5 52) leaf87 node176
theorem node178 : walk (pool.drop 28) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  both ⟨38,1728,6444,tab5 38⟩ (pool.drop 29) 4 28704 ((full &&& tab5 62) &&& tab5 57) leaf93 leaf94
theorem node179 : walk (pool.drop 27) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨41,4107,9396,tab5 41⟩ (pool.drop 28) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node178
theorem node180 : walk (pool.drop 26) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node179
theorem node181 : walk (pool.drop 25) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node180
theorem node182 : walk (pool.drop 24) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 4 28704 ((full &&& tab5 62) &&& tab5 57) leaf92 node181
theorem node183 : walk (pool.drop 23) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node182
theorem node184 : walk (pool.drop 22) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 4 28704 ((full &&& tab5 62) &&& tab5 57) node177 node183
theorem node185 : walk (pool.drop 21) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 4 28704 ((full &&& tab5 62) &&& tab5 57) leaf86 node184
theorem node186 : walk (pool.drop 20) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node185
theorem node187 : walk (pool.drop 19) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node186
theorem node188 : walk (pool.drop 18) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node187
theorem node189 : walk (pool.drop 17) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node188
theorem node190 : walk (pool.drop 16) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node189
theorem node191 : walk (pool.drop 15) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 4 28704 ((full &&& tab5 62) &&& tab5 57) node173 node190
theorem node192 : walk (pool.drop 14) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node191
theorem node193 : walk (pool.drop 13) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node192
theorem node194 : walk (pool.drop 12) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node193
theorem node195 : walk (pool.drop 11) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  skip ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 4 28704 ((full &&& tab5 62) &&& tab5 57) (by decide +kernel) node194
theorem node196 : walk (pool.drop 10) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  both ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 4 28704 ((full &&& tab5 62) &&& tab5 57) node167 node195
theorem node197 : walk (pool.drop 9) 5 28704 ((full &&& tab5 62) &&& tab5 57) :=
  both ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 4 28704 ((full &&& tab5 62) &&& tab5 57) node151 node196
theorem node198 : walk (pool.drop 26) 4 16384 (((full &&& tab5 62) &&& tab5 56) &&& tab5 52) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 16384 (((full &&& tab5 62) &&& tab5 56) &&& tab5 52) leaf98 leaf99
theorem node199 : walk (pool.drop 25) 4 16384 (((full &&& tab5 62) &&& tab5 56) &&& tab5 52) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 16384 (((full &&& tab5 62) &&& tab5 56) &&& tab5 52) leaf97 node198
theorem node200 : walk (pool.drop 24) 4 16384 (((full &&& tab5 62) &&& tab5 56) &&& tab5 52) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 16384 (((full &&& tab5 62) &&& tab5 56) &&& tab5 52) leaf96 node199
theorem node201 : walk (pool.drop 23) 4 16384 (((full &&& tab5 62) &&& tab5 56) &&& tab5 52) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 16384 (((full &&& tab5 62) &&& tab5 56) &&& tab5 52) leaf95 node200
theorem node202 : walk (pool.drop 28) 5 28704 ((full &&& tab5 62) &&& tab5 56) :=
  both ⟨38,1728,6444,tab5 38⟩ (pool.drop 29) 4 28704 ((full &&& tab5 62) &&& tab5 56) leaf101 leaf102
theorem node203 : walk (pool.drop 27) 5 28704 ((full &&& tab5 62) &&& tab5 56) :=
  skip ⟨41,4107,9396,tab5 41⟩ (pool.drop 28) 4 28704 ((full &&& tab5 62) &&& tab5 56) (by decide +kernel) node202
theorem node204 : walk (pool.drop 26) 5 28704 ((full &&& tab5 62) &&& tab5 56) :=
  skip ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 4 28704 ((full &&& tab5 62) &&& tab5 56) (by decide +kernel) node203
theorem node205 : walk (pool.drop 25) 5 28704 ((full &&& tab5 62) &&& tab5 56) :=
  skip ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 4 28704 ((full &&& tab5 62) &&& tab5 56) (by decide +kernel) node204
theorem node206 : walk (pool.drop 24) 5 28704 ((full &&& tab5 62) &&& tab5 56) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 4 28704 ((full &&& tab5 62) &&& tab5 56) leaf100 node205
theorem node207 : walk (pool.drop 23) 5 28704 ((full &&& tab5 62) &&& tab5 56) :=
  skip ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 4 28704 ((full &&& tab5 62) &&& tab5 56) (by decide +kernel) node206
theorem node208 : walk (pool.drop 22) 5 28704 ((full &&& tab5 62) &&& tab5 56) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 4 28704 ((full &&& tab5 62) &&& tab5 56) node201 node207
theorem node209 : walk (pool.drop 26) 4 512 (((full &&& tab5 62) &&& tab5 49) &&& tab5 44) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 512 (((full &&& tab5 62) &&& tab5 49) &&& tab5 44) leaf103 leaf104
theorem node210 : walk (pool.drop 25) 5 16992 ((full &&& tab5 62) &&& tab5 49) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 4 16992 ((full &&& tab5 62) &&& tab5 49) node209 leaf105
theorem node211 : walk (pool.drop 24) 6 32736 (full &&& tab5 62) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 5 32736 (full &&& tab5 62) node210 leaf106
theorem node212 : walk (pool.drop 23) 6 32736 (full &&& tab5 62) :=
  skip ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 5 32736 (full &&& tab5 62) (by decide +kernel) node211
theorem node213 : walk (pool.drop 22) 6 32736 (full &&& tab5 62) :=
  skip ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 5 32736 (full &&& tab5 62) (by decide +kernel) node212
theorem node214 : walk (pool.drop 21) 6 32736 (full &&& tab5 62) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 5 32736 (full &&& tab5 62) node208 node213
theorem node215 : walk (pool.drop 20) 6 32736 (full &&& tab5 62) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 5 32736 (full &&& tab5 62) (by decide +kernel) node214
theorem node216 : walk (pool.drop 19) 6 32736 (full &&& tab5 62) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 5 32736 (full &&& tab5 62) (by decide +kernel) node215
theorem node217 : walk (pool.drop 18) 6 32736 (full &&& tab5 62) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 5 32736 (full &&& tab5 62) (by decide +kernel) node216
theorem node218 : walk (pool.drop 17) 6 32736 (full &&& tab5 62) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 5 32736 (full &&& tab5 62) (by decide +kernel) node217
theorem node219 : walk (pool.drop 16) 6 32736 (full &&& tab5 62) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 5 32736 (full &&& tab5 62) (by decide +kernel) node218
theorem node220 : walk (pool.drop 15) 6 32736 (full &&& tab5 62) :=
  skip ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 5 32736 (full &&& tab5 62) (by decide +kernel) node219
theorem node221 : walk (pool.drop 14) 6 32736 (full &&& tab5 62) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 5 32736 (full &&& tab5 62) (by decide +kernel) node220
theorem node222 : walk (pool.drop 13) 6 32736 (full &&& tab5 62) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 5 32736 (full &&& tab5 62) (by decide +kernel) node221
theorem node223 : walk (pool.drop 12) 6 32736 (full &&& tab5 62) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 5 32736 (full &&& tab5 62) (by decide +kernel) node222
theorem node224 : walk (pool.drop 11) 6 32736 (full &&& tab5 62) :=
  skip ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 5 32736 (full &&& tab5 62) (by decide +kernel) node223
theorem node225 : walk (pool.drop 10) 6 32736 (full &&& tab5 62) :=
  skip ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 5 32736 (full &&& tab5 62) (by decide +kernel) node224
theorem node226 : walk (pool.drop 9) 6 32736 (full &&& tab5 62) :=
  skip ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 5 32736 (full &&& tab5 62) (by decide +kernel) node225
theorem node227 : walk (pool.drop 8) 6 32736 (full &&& tab5 62) :=
  both ⟨57,3,28732,tab5 57⟩ (pool.drop 9) 5 32736 (full &&& tab5 62) node197 node226
theorem node228 : walk (pool.drop 7) 6 32736 (full &&& tab5 62) :=
  skip ⟨58,32,29122,tab5 58⟩ (pool.drop 8) 5 32736 (full &&& tab5 62) (by decide +kernel) node227
theorem node229 : walk (pool.drop 6) 6 32736 (full &&& tab5 62) :=
  both ⟨60,0,32257,tab5 60⟩ (pool.drop 7) 5 32736 (full &&& tab5 62) node138 node228
theorem node230 : walk (pool.drop 5) 6 32736 (full &&& tab5 62) :=
  skip ⟨31,26896,5871,tab5 31⟩ (pool.drop 6) 5 32736 (full &&& tab5 62) (by decide +kernel) node229
theorem node231 : walk (pool.drop 4) 6 32736 (full &&& tab5 62) :=
  skip ⟨47,5256,11127,tab5 47⟩ (pool.drop 5) 5 32736 (full &&& tab5 62) (by decide +kernel) node230
theorem node232 : walk (pool.drop 3) 6 32736 (full &&& tab5 62) :=
  skip ⟨55,580,19899,tab5 55⟩ (pool.drop 4) 5 32736 (full &&& tab5 62) (by decide +kernel) node231
theorem node233 : walk (pool.drop 2) 6 32736 (full &&& tab5 62) :=
  skip ⟨59,34,29149,tab5 59⟩ (pool.drop 3) 5 32736 (full &&& tab5 62) (by decide +kernel) node232
theorem node234 : walk (pool.drop 1) 6 32736 (full &&& tab5 62) :=
  both ⟨61,1,32286,tab5 61⟩ (pool.drop 2) 5 32736 (full &&& tab5 62) node81 node233
theorem node235 : walk (pool.drop 21) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) leaf111 leaf112
theorem node236 : walk (pool.drop 20) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) (by decide +kernel) node235
theorem node237 : walk (pool.drop 19) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) (by decide +kernel) node236
theorem node238 : walk (pool.drop 18) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) (by decide +kernel) node237
theorem node239 : walk (pool.drop 17) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) (by decide +kernel) node238
theorem node240 : walk (pool.drop 16) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) (by decide +kernel) node239
theorem node241 : walk (pool.drop 15) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) leaf110 node240
theorem node242 : walk (pool.drop 14) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) (by decide +kernel) node241
theorem node243 : walk (pool.drop 13) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) (by decide +kernel) node242
theorem node244 : walk (pool.drop 12) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) (by decide +kernel) node243
theorem node245 : walk (pool.drop 11) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) leaf109 node244
theorem node246 : walk (pool.drop 10) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  both ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) leaf108 node245
theorem node247 : walk (pool.drop 9) 4 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) :=
  both ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 3 28672 (((full &&& tab5 60) &&& tab5 58) &&& tab5 57) leaf107 node246
theorem node248 : walk (pool.drop 26) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf125 leaf126
theorem node249 : walk (pool.drop 25) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf124 node248
theorem node250 : walk (pool.drop 24) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf123 node249
theorem node251 : walk (pool.drop 23) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf122 node250
theorem node252 : walk (pool.drop 22) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf121 node251
theorem node253 : walk (pool.drop 21) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf120 node252
theorem node254 : walk (pool.drop 20) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf119 node253
theorem node255 : walk (pool.drop 19) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) (by decide +kernel) node254
theorem node256 : walk (pool.drop 18) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) (by decide +kernel) node255
theorem node257 : walk (pool.drop 17) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) (by decide +kernel) node256
theorem node258 : walk (pool.drop 16) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) (by decide +kernel) node257
theorem node259 : walk (pool.drop 15) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf118 node258
theorem node260 : walk (pool.drop 14) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf117 node259
theorem node261 : walk (pool.drop 13) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf116 node260
theorem node262 : walk (pool.drop 12) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf115 node261
theorem node263 : walk (pool.drop 11) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf114 node262
theorem node264 : walk (pool.drop 10) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) :=
  both ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 54) leaf113 node263
theorem node265 : walk (pool.drop 26) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf138 leaf139
theorem node266 : walk (pool.drop 25) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf137 node265
theorem node267 : walk (pool.drop 24) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf136 node266
theorem node268 : walk (pool.drop 23) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf135 node267
theorem node269 : walk (pool.drop 22) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf134 node268
theorem node270 : walk (pool.drop 21) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf133 node269
theorem node271 : walk (pool.drop 20) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf132 node270
theorem node272 : walk (pool.drop 19) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) (by decide +kernel) node271
theorem node273 : walk (pool.drop 18) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) (by decide +kernel) node272
theorem node274 : walk (pool.drop 17) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) (by decide +kernel) node273
theorem node275 : walk (pool.drop 16) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) (by decide +kernel) node274
theorem node276 : walk (pool.drop 15) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf131 node275
theorem node277 : walk (pool.drop 14) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf130 node276
theorem node278 : walk (pool.drop 13) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf129 node277
theorem node279 : walk (pool.drop 12) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf128 node278
theorem node280 : walk (pool.drop 11) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 53) leaf127 node279
theorem node281 : walk (pool.drop 26) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) leaf150 leaf151
theorem node282 : walk (pool.drop 25) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) leaf149 node281
theorem node283 : walk (pool.drop 24) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) leaf148 node282
theorem node284 : walk (pool.drop 23) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) leaf147 node283
theorem node285 : walk (pool.drop 22) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) leaf146 node284
theorem node286 : walk (pool.drop 21) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) leaf145 node285
theorem node287 : walk (pool.drop 20) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  both ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) leaf144 node286
theorem node288 : walk (pool.drop 19) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) (by decide +kernel) node287
theorem node289 : walk (pool.drop 18) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) (by decide +kernel) node288
theorem node290 : walk (pool.drop 17) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) (by decide +kernel) node289
theorem node291 : walk (pool.drop 16) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) (by decide +kernel) node290
theorem node292 : walk (pool.drop 15) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) leaf143 node291
theorem node293 : walk (pool.drop 14) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  both ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) leaf142 node292
theorem node294 : walk (pool.drop 13) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  both ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) leaf141 node293
theorem node295 : walk (pool.drop 12) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) :=
  both ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 51) leaf140 node294
theorem node296 : walk (pool.drop 24) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) leaf159 leaf160
theorem node297 : walk (pool.drop 23) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) leaf158 node296
theorem node298 : walk (pool.drop 22) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 3 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) leaf157 node297
theorem node299 : walk (pool.drop 21) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) leaf156 node298
theorem node300 : walk (pool.drop 20) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) (by decide +kernel) node299
theorem node301 : walk (pool.drop 19) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) :=
  both ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) leaf155 node300
theorem node302 : walk (pool.drop 18) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) :=
  both ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) leaf154 node301
theorem node303 : walk (pool.drop 17) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) :=
  both ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) leaf153 node302
theorem node304 : walk (pool.drop 16) 4 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) :=
  both ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 4096 (((full &&& tab5 60) &&& tab5 58) &&& tab5 39) leaf152 node303
theorem node305 : walk (pool.drop 26) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 52) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 52) leaf165 leaf166
theorem node306 : walk (pool.drop 25) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 52) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 52) leaf164 node305
theorem node307 : walk (pool.drop 24) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 52) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 52) leaf163 node306
theorem node308 : walk (pool.drop 23) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 52) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 52) leaf162 node307
theorem node309 : walk (pool.drop 26) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 50) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 50) leaf169 leaf170
theorem node310 : walk (pool.drop 25) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 50) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 50) leaf168 node309
theorem node311 : walk (pool.drop 24) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 50) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 50) leaf167 node310
theorem node312 : walk (pool.drop 26) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 49) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 49) leaf172 leaf173
theorem node313 : walk (pool.drop 25) 4 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 49) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 16384 (((full &&& tab5 60) &&& tab5 58) &&& tab5 49) leaf171 node312
theorem node314 : walk (pool.drop 29) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  both ⟨37,1549,6354,tab5 37⟩ (pool.drop 30) 4 28672 ((full &&& tab5 60) &&& tab5 58) leaf175 leaf176
theorem node315 : walk (pool.drop 28) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  both ⟨38,1728,6444,tab5 38⟩ (pool.drop 29) 4 28672 ((full &&& tab5 60) &&& tab5 58) leaf174 node314
theorem node316 : walk (pool.drop 27) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  skip ⟨41,4107,9396,tab5 41⟩ (pool.drop 28) 4 28672 ((full &&& tab5 60) &&& tab5 58) (by decide +kernel) node315
theorem node317 : walk (pool.drop 26) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  skip ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 4 28672 ((full &&& tab5 60) &&& tab5 58) (by decide +kernel) node316
theorem node318 : walk (pool.drop 25) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  skip ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 4 28672 ((full &&& tab5 60) &&& tab5 58) (by decide +kernel) node317
theorem node319 : walk (pool.drop 24) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 4 28672 ((full &&& tab5 60) &&& tab5 58) node313 node318
theorem node320 : walk (pool.drop 23) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 4 28672 ((full &&& tab5 60) &&& tab5 58) node311 node319
theorem node321 : walk (pool.drop 22) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 4 28672 ((full &&& tab5 60) &&& tab5 58) node308 node320
theorem node322 : walk (pool.drop 21) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 4 28672 ((full &&& tab5 60) &&& tab5 58) leaf161 node321
theorem node323 : walk (pool.drop 20) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 4 28672 ((full &&& tab5 60) &&& tab5 58) (by decide +kernel) node322
theorem node324 : walk (pool.drop 19) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 4 28672 ((full &&& tab5 60) &&& tab5 58) (by decide +kernel) node323
theorem node325 : walk (pool.drop 18) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 4 28672 ((full &&& tab5 60) &&& tab5 58) (by decide +kernel) node324
theorem node326 : walk (pool.drop 17) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 4 28672 ((full &&& tab5 60) &&& tab5 58) (by decide +kernel) node325
theorem node327 : walk (pool.drop 16) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 4 28672 ((full &&& tab5 60) &&& tab5 58) (by decide +kernel) node326
theorem node328 : walk (pool.drop 15) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 4 28672 ((full &&& tab5 60) &&& tab5 58) node304 node327
theorem node329 : walk (pool.drop 14) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 4 28672 ((full &&& tab5 60) &&& tab5 58) (by decide +kernel) node328
theorem node330 : walk (pool.drop 13) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 4 28672 ((full &&& tab5 60) &&& tab5 58) (by decide +kernel) node329
theorem node331 : walk (pool.drop 12) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 4 28672 ((full &&& tab5 60) &&& tab5 58) (by decide +kernel) node330
theorem node332 : walk (pool.drop 11) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 4 28672 ((full &&& tab5 60) &&& tab5 58) node295 node331
theorem node333 : walk (pool.drop 10) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  both ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 4 28672 ((full &&& tab5 60) &&& tab5 58) node280 node332
theorem node334 : walk (pool.drop 9) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  both ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 4 28672 ((full &&& tab5 60) &&& tab5 58) node264 node333
theorem node335 : walk (pool.drop 8) 5 28672 ((full &&& tab5 60) &&& tab5 58) :=
  both ⟨57,3,28732,tab5 57⟩ (pool.drop 9) 4 28672 ((full &&& tab5 60) &&& tab5 58) node247 node334
theorem node336 : walk (pool.drop 26) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) leaf187 leaf188
theorem node337 : walk (pool.drop 25) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) leaf186 node336
theorem node338 : walk (pool.drop 24) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) leaf185 node337
theorem node339 : walk (pool.drop 23) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) leaf184 node338
theorem node340 : walk (pool.drop 22) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  skip ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) (by decide +kernel) node339
theorem node341 : walk (pool.drop 21) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) leaf183 node340
theorem node342 : walk (pool.drop 20) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  both ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) leaf182 node341
theorem node343 : walk (pool.drop 19) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) (by decide +kernel) node342
theorem node344 : walk (pool.drop 18) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  both ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) leaf181 node343
theorem node345 : walk (pool.drop 17) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  both ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) leaf180 node344
theorem node346 : walk (pool.drop 16) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  both ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) leaf179 node345
theorem node347 : walk (pool.drop 15) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  skip ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) (by decide +kernel) node346
theorem node348 : walk (pool.drop 14) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  both ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) leaf178 node347
theorem node349 : walk (pool.drop 13) 4 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) :=
  both ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 3 512 (((full &&& tab5 60) &&& tab5 51) &&& tab5 46) leaf177 node348
theorem node350 : walk (pool.drop 25) 4 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) leaf197 leaf198
theorem node351 : walk (pool.drop 24) 4 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) :=
  skip ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) (by decide +kernel) node350
theorem node352 : walk (pool.drop 23) 4 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 3 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) leaf196 node351
theorem node353 : walk (pool.drop 22) 4 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 3 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) leaf195 node352
theorem node354 : walk (pool.drop 21) 4 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 3 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) leaf194 node353
theorem node355 : walk (pool.drop 20) 4 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) :=
  both ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 3 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) leaf193 node354
theorem node356 : walk (pool.drop 19) 4 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) :=
  both ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 3 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) leaf192 node355
theorem node357 : walk (pool.drop 18) 4 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) :=
  both ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 3 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) leaf191 node356
theorem node358 : walk (pool.drop 17) 4 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 3 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) (by decide +kernel) node357
theorem node359 : walk (pool.drop 16) 4 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) :=
  both ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 3 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) leaf190 node358
theorem node360 : walk (pool.drop 15) 4 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) :=
  both ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 3 1 (((full &&& tab5 60) &&& tab5 51) &&& tab5 43) leaf189 node359
theorem node361 : walk (pool.drop 22) 4 16385 (((full &&& tab5 60) &&& tab5 51) &&& tab5 56) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 3 16385 (((full &&& tab5 60) &&& tab5 51) &&& tab5 56) leaf200 leaf201
theorem node362 : walk (pool.drop 29) 4 0 (((full &&& tab5 60) &&& tab5 51) &&& tab5 42) :=
  both ⟨37,1549,6354,tab5 37⟩ (pool.drop 30) 3 0 (((full &&& tab5 60) &&& tab5 51) &&& tab5 42) leaf206 leaf207
theorem node363 : walk (pool.drop 28) 4 0 (((full &&& tab5 60) &&& tab5 51) &&& tab5 42) :=
  both ⟨38,1728,6444,tab5 38⟩ (pool.drop 29) 3 0 (((full &&& tab5 60) &&& tab5 51) &&& tab5 42) leaf205 node362
theorem node364 : walk (pool.drop 27) 4 0 (((full &&& tab5 60) &&& tab5 51) &&& tab5 42) :=
  both ⟨41,4107,9396,tab5 41⟩ (pool.drop 28) 3 0 (((full &&& tab5 60) &&& tab5 51) &&& tab5 42) leaf204 node363
theorem node365 : walk (pool.drop 26) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 4 16897 ((full &&& tab5 60) &&& tab5 51) node364 leaf208
theorem node366 : walk (pool.drop 25) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 4 16897 ((full &&& tab5 60) &&& tab5 51) leaf203 node365
theorem node367 : walk (pool.drop 24) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  skip ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 4 16897 ((full &&& tab5 60) &&& tab5 51) (by decide +kernel) node366
theorem node368 : walk (pool.drop 23) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 4 16897 ((full &&& tab5 60) &&& tab5 51) leaf202 node367
theorem node369 : walk (pool.drop 22) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  skip ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 4 16897 ((full &&& tab5 60) &&& tab5 51) (by decide +kernel) node368
theorem node370 : walk (pool.drop 21) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 4 16897 ((full &&& tab5 60) &&& tab5 51) node361 node369
theorem node371 : walk (pool.drop 20) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  both ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 4 16897 ((full &&& tab5 60) &&& tab5 51) leaf199 node370
theorem node372 : walk (pool.drop 19) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 4 16897 ((full &&& tab5 60) &&& tab5 51) (by decide +kernel) node371
theorem node373 : walk (pool.drop 18) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 4 16897 ((full &&& tab5 60) &&& tab5 51) (by decide +kernel) node372
theorem node374 : walk (pool.drop 17) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 4 16897 ((full &&& tab5 60) &&& tab5 51) (by decide +kernel) node373
theorem node375 : walk (pool.drop 16) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 4 16897 ((full &&& tab5 60) &&& tab5 51) (by decide +kernel) node374
theorem node376 : walk (pool.drop 15) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  skip ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 4 16897 ((full &&& tab5 60) &&& tab5 51) (by decide +kernel) node375
theorem node377 : walk (pool.drop 14) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  both ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 4 16897 ((full &&& tab5 60) &&& tab5 51) node360 node376
theorem node378 : walk (pool.drop 13) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 4 16897 ((full &&& tab5 60) &&& tab5 51) (by decide +kernel) node377
theorem node379 : walk (pool.drop 12) 5 16897 ((full &&& tab5 60) &&& tab5 51) :=
  both ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 4 16897 ((full &&& tab5 60) &&& tab5 51) node349 node378
theorem node380 : walk (pool.drop 26) 4 16384 (((full &&& tab5 60) &&& tab5 56) &&& tab5 50) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 16384 (((full &&& tab5 60) &&& tab5 56) &&& tab5 50) leaf212 leaf213
theorem node381 : walk (pool.drop 25) 4 16384 (((full &&& tab5 60) &&& tab5 56) &&& tab5 50) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 16384 (((full &&& tab5 60) &&& tab5 56) &&& tab5 50) leaf211 node380
theorem node382 : walk (pool.drop 24) 4 16384 (((full &&& tab5 60) &&& tab5 56) &&& tab5 50) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 16384 (((full &&& tab5 60) &&& tab5 56) &&& tab5 50) leaf210 node381
theorem node383 : walk (pool.drop 28) 5 28673 ((full &&& tab5 60) &&& tab5 56) :=
  both ⟨38,1728,6444,tab5 38⟩ (pool.drop 29) 4 28673 ((full &&& tab5 60) &&& tab5 56) leaf214 leaf215
theorem node384 : walk (pool.drop 27) 5 28673 ((full &&& tab5 60) &&& tab5 56) :=
  skip ⟨41,4107,9396,tab5 41⟩ (pool.drop 28) 4 28673 ((full &&& tab5 60) &&& tab5 56) (by decide +kernel) node383
theorem node385 : walk (pool.drop 26) 5 28673 ((full &&& tab5 60) &&& tab5 56) :=
  skip ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 4 28673 ((full &&& tab5 60) &&& tab5 56) (by decide +kernel) node384
theorem node386 : walk (pool.drop 25) 5 28673 ((full &&& tab5 60) &&& tab5 56) :=
  skip ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 4 28673 ((full &&& tab5 60) &&& tab5 56) (by decide +kernel) node385
theorem node387 : walk (pool.drop 24) 5 28673 ((full &&& tab5 60) &&& tab5 56) :=
  skip ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 4 28673 ((full &&& tab5 60) &&& tab5 56) (by decide +kernel) node386
theorem node388 : walk (pool.drop 23) 5 28673 ((full &&& tab5 60) &&& tab5 56) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 4 28673 ((full &&& tab5 60) &&& tab5 56) node382 node387
theorem node389 : walk (pool.drop 22) 5 28673 ((full &&& tab5 60) &&& tab5 56) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 4 28673 ((full &&& tab5 60) &&& tab5 56) leaf209 node388
theorem node390 : walk (pool.drop 26) 4 512 (((full &&& tab5 60) &&& tab5 50) &&& tab5 44) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 512 (((full &&& tab5 60) &&& tab5 50) &&& tab5 44) leaf217 leaf218
theorem node391 : walk (pool.drop 29) 4 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 42) :=
  both ⟨37,1549,6354,tab5 37⟩ (pool.drop 30) 3 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 42) leaf221 leaf222
theorem node392 : walk (pool.drop 28) 4 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 42) :=
  both ⟨38,1728,6444,tab5 38⟩ (pool.drop 29) 3 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 42) leaf220 node391
theorem node393 : walk (pool.drop 27) 4 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 42) :=
  both ⟨41,4107,9396,tab5 41⟩ (pool.drop 28) 3 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 42) leaf219 node392
theorem node394 : walk (pool.drop 29) 4 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 41) :=
  both ⟨37,1549,6354,tab5 37⟩ (pool.drop 30) 3 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 41) leaf224 leaf225
theorem node395 : walk (pool.drop 28) 4 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 41) :=
  both ⟨38,1728,6444,tab5 38⟩ (pool.drop 29) 3 0 (((full &&& tab5 60) &&& tab5 50) &&& tab5 41) leaf223 node394
theorem node396 : walk (pool.drop 27) 5 16896 ((full &&& tab5 60) &&& tab5 50) :=
  both ⟨41,4107,9396,tab5 41⟩ (pool.drop 28) 4 16896 ((full &&& tab5 60) &&& tab5 50) node395 leaf226
theorem node397 : walk (pool.drop 26) 5 16896 ((full &&& tab5 60) &&& tab5 50) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 4 16896 ((full &&& tab5 60) &&& tab5 50) node393 node396
theorem node398 : walk (pool.drop 25) 5 16896 ((full &&& tab5 60) &&& tab5 50) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 4 16896 ((full &&& tab5 60) &&& tab5 50) node390 node397
theorem node399 : walk (pool.drop 24) 5 16896 ((full &&& tab5 60) &&& tab5 50) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 4 16896 ((full &&& tab5 60) &&& tab5 50) leaf216 node398
theorem node400 : walk (pool.drop 23) 6 32257 (full &&& tab5 60) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 5 32257 (full &&& tab5 60) node399 leaf227
theorem node401 : walk (pool.drop 22) 6 32257 (full &&& tab5 60) :=
  skip ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 5 32257 (full &&& tab5 60) (by decide +kernel) node400
theorem node402 : walk (pool.drop 21) 6 32257 (full &&& tab5 60) :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 5 32257 (full &&& tab5 60) node389 node401
theorem node403 : walk (pool.drop 20) 6 32257 (full &&& tab5 60) :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 5 32257 (full &&& tab5 60) (by decide +kernel) node402
theorem node404 : walk (pool.drop 19) 6 32257 (full &&& tab5 60) :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 5 32257 (full &&& tab5 60) (by decide +kernel) node403
theorem node405 : walk (pool.drop 18) 6 32257 (full &&& tab5 60) :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 5 32257 (full &&& tab5 60) (by decide +kernel) node404
theorem node406 : walk (pool.drop 17) 6 32257 (full &&& tab5 60) :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 5 32257 (full &&& tab5 60) (by decide +kernel) node405
theorem node407 : walk (pool.drop 16) 6 32257 (full &&& tab5 60) :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 5 32257 (full &&& tab5 60) (by decide +kernel) node406
theorem node408 : walk (pool.drop 15) 6 32257 (full &&& tab5 60) :=
  skip ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 5 32257 (full &&& tab5 60) (by decide +kernel) node407
theorem node409 : walk (pool.drop 14) 6 32257 (full &&& tab5 60) :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 5 32257 (full &&& tab5 60) (by decide +kernel) node408
theorem node410 : walk (pool.drop 13) 6 32257 (full &&& tab5 60) :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 5 32257 (full &&& tab5 60) (by decide +kernel) node409
theorem node411 : walk (pool.drop 12) 6 32257 (full &&& tab5 60) :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 5 32257 (full &&& tab5 60) (by decide +kernel) node410
theorem node412 : walk (pool.drop 11) 6 32257 (full &&& tab5 60) :=
  both ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 5 32257 (full &&& tab5 60) node379 node411
theorem node413 : walk (pool.drop 10) 6 32257 (full &&& tab5 60) :=
  skip ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 5 32257 (full &&& tab5 60) (by decide +kernel) node412
theorem node414 : walk (pool.drop 9) 6 32257 (full &&& tab5 60) :=
  skip ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 5 32257 (full &&& tab5 60) (by decide +kernel) node413
theorem node415 : walk (pool.drop 8) 6 32257 (full &&& tab5 60) :=
  skip ⟨57,3,28732,tab5 57⟩ (pool.drop 9) 5 32257 (full &&& tab5 60) (by decide +kernel) node414
theorem node416 : walk (pool.drop 7) 6 32257 (full &&& tab5 60) :=
  both ⟨58,32,29122,tab5 58⟩ (pool.drop 8) 5 32257 (full &&& tab5 60) node335 node415
theorem node417 : walk (pool.drop 26) 4 16384 (((full &&& tab5 56) &&& tab5 52) &&& tab5 50) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 3 16384 (((full &&& tab5 56) &&& tab5 52) &&& tab5 50) leaf230 leaf231
theorem node418 : walk (pool.drop 25) 4 16384 (((full &&& tab5 56) &&& tab5 52) &&& tab5 50) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 3 16384 (((full &&& tab5 56) &&& tab5 52) &&& tab5 50) leaf229 node417
theorem node419 : walk (pool.drop 24) 4 16384 (((full &&& tab5 56) &&& tab5 52) &&& tab5 50) :=
  both ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 3 16384 (((full &&& tab5 56) &&& tab5 52) &&& tab5 50) leaf228 node418
theorem node420 : walk (pool.drop 29) 4 0 (((full &&& tab5 56) &&& tab5 52) &&& tab5 42) :=
  both ⟨37,1549,6354,tab5 37⟩ (pool.drop 30) 3 0 (((full &&& tab5 56) &&& tab5 52) &&& tab5 42) leaf235 leaf236
theorem node421 : walk (pool.drop 28) 4 0 (((full &&& tab5 56) &&& tab5 52) &&& tab5 42) :=
  both ⟨38,1728,6444,tab5 38⟩ (pool.drop 29) 3 0 (((full &&& tab5 56) &&& tab5 52) &&& tab5 42) leaf234 node420
theorem node422 : walk (pool.drop 27) 4 0 (((full &&& tab5 56) &&& tab5 52) &&& tab5 42) :=
  both ⟨41,4107,9396,tab5 41⟩ (pool.drop 28) 3 0 (((full &&& tab5 56) &&& tab5 52) &&& tab5 42) leaf233 node421
theorem node423 : walk (pool.drop 29) 4 0 (((full &&& tab5 56) &&& tab5 52) &&& tab5 38) :=
  both ⟨37,1549,6354,tab5 37⟩ (pool.drop 30) 3 0 (((full &&& tab5 56) &&& tab5 52) &&& tab5 38) leaf237 leaf238
theorem node424 : walk (pool.drop 28) 5 16385 ((full &&& tab5 56) &&& tab5 52) :=
  both ⟨38,1728,6444,tab5 38⟩ (pool.drop 29) 4 16385 ((full &&& tab5 56) &&& tab5 52) node423 leaf239
theorem node425 : walk (pool.drop 27) 5 16385 ((full &&& tab5 56) &&& tab5 52) :=
  skip ⟨41,4107,9396,tab5 41⟩ (pool.drop 28) 4 16385 ((full &&& tab5 56) &&& tab5 52) (by decide +kernel) node424
theorem node426 : walk (pool.drop 26) 5 16385 ((full &&& tab5 56) &&& tab5 52) :=
  both ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 4 16385 ((full &&& tab5 56) &&& tab5 52) node422 node425
theorem node427 : walk (pool.drop 25) 5 16385 ((full &&& tab5 56) &&& tab5 52) :=
  both ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 4 16385 ((full &&& tab5 56) &&& tab5 52) leaf232 node426
theorem node428 : walk (pool.drop 24) 5 16385 ((full &&& tab5 56) &&& tab5 52) :=
  skip ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 4 16385 ((full &&& tab5 56) &&& tab5 52) (by decide +kernel) node427
theorem node429 : walk (pool.drop 23) 5 16385 ((full &&& tab5 56) &&& tab5 52) :=
  both ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 4 16385 ((full &&& tab5 56) &&& tab5 52) node419 node428
theorem node430 : walk (pool.drop 31) 5 4128 ((full &&& tab5 56) &&& tab5 38) :=
  both ⟨28,26624,5905,tab5 28⟩ (pool.drop 32) 4 4128 ((full &&& tab5 56) &&& tab5 38) leaf241 leaf242
theorem node431 : walk (pool.drop 30) 5 4128 ((full &&& tab5 56) &&& tab5 38) :=
  skip ⟨35,238,5905,tab5 35⟩ (pool.drop 31) 4 4128 ((full &&& tab5 56) &&& tab5 38) (by decide +kernel) node430
theorem node432 : walk (pool.drop 29) 5 4128 ((full &&& tab5 56) &&& tab5 38) :=
  both ⟨37,1549,6354,tab5 37⟩ (pool.drop 30) 4 4128 ((full &&& tab5 56) &&& tab5 38) leaf240 node431
theorem node433 : walk (pool.drop 28) 6 28707 (full &&& tab5 56) :=
  both ⟨38,1728,6444,tab5 38⟩ (pool.drop 29) 5 28707 (full &&& tab5 56) node432 leaf243
theorem node434 : walk (pool.drop 27) 6 28707 (full &&& tab5 56) :=
  skip ⟨41,4107,9396,tab5 41⟩ (pool.drop 28) 5 28707 (full &&& tab5 56) (by decide +kernel) node433
theorem node435 : walk (pool.drop 26) 6 28707 (full &&& tab5 56) :=
  skip ⟨42,4256,9546,tab5 42⟩ (pool.drop 27) 5 28707 (full &&& tab5 56) (by decide +kernel) node434
theorem node436 : walk (pool.drop 25) 6 28707 (full &&& tab5 56) :=
  skip ⟨44,5120,10889,tab5 44⟩ (pool.drop 26) 5 28707 (full &&& tab5 56) (by decide +kernel) node435
theorem node437 : walk (pool.drop 24) 6 28707 (full &&& tab5 56) :=
  skip ⟨49,7,17016,tab5 49⟩ (pool.drop 25) 5 28707 (full &&& tab5 56) (by decide +kernel) node436
theorem node438 : walk (pool.drop 23) 6 28707 (full &&& tab5 56) :=
  skip ⟨50,96,17286,tab5 50⟩ (pool.drop 24) 5 28707 (full &&& tab5 56) (by decide +kernel) node437
theorem node439 : walk (pool.drop 22) 6 28707 (full &&& tab5 56) :=
  both ⟨52,512,19525,tab5 52⟩ (pool.drop 23) 5 28707 (full &&& tab5 56) node429 node438
theorem node440 : walk (pool.drop 21) 7 32767 full :=
  both ⟨56,0,28707,tab5 56⟩ (pool.drop 22) 6 32767 full node439 leaf244
theorem node441 : walk (pool.drop 20) 7 32767 full :=
  skip ⟨15,15768,16999,tab5 15⟩ (pool.drop 21) 6 32767 full (by decide +kernel) node440
theorem node442 : walk (pool.drop 19) 7 32767 full :=
  skip ⟨23,19284,9387,tab5 23⟩ (pool.drop 20) 6 32767 full (by decide +kernel) node441
theorem node443 : walk (pool.drop 18) 7 32767 full :=
  skip ⟨27,24882,6349,tab5 27⟩ (pool.drop 19) 6 32767 full (by decide +kernel) node442
theorem node444 : walk (pool.drop 17) 7 32767 full :=
  skip ⟨29,26641,5902,tab5 29⟩ (pool.drop 18) 6 32767 full (by decide +kernel) node443
theorem node445 : walk (pool.drop 16) 7 32767 full :=
  skip ⟨30,26880,5872,tab5 30⟩ (pool.drop 17) 6 32767 full (by decide +kernel) node444
theorem node446 : walk (pool.drop 15) 7 32767 full :=
  skip ⟨39,1740,6451,tab5 39⟩ (pool.drop 16) 6 32767 full (by decide +kernel) node445
theorem node447 : walk (pool.drop 14) 7 32767 full :=
  skip ⟨43,4266,9557,tab5 43⟩ (pool.drop 15) 6 32767 full (by decide +kernel) node446
theorem node448 : walk (pool.drop 13) 7 32767 full :=
  skip ⟨45,5129,10902,tab5 45⟩ (pool.drop 14) 6 32767 full (by decide +kernel) node447
theorem node449 : walk (pool.drop 12) 7 32767 full :=
  skip ⟨46,5248,11112,tab5 46⟩ (pool.drop 13) 6 32767 full (by decide +kernel) node448
theorem node450 : walk (pool.drop 11) 7 32767 full :=
  skip ⟨51,102,17305,tab5 51⟩ (pool.drop 12) 6 32767 full (by decide +kernel) node449
theorem node451 : walk (pool.drop 10) 7 32767 full :=
  skip ⟨53,517,19546,tab5 53⟩ (pool.drop 11) 6 32767 full (by decide +kernel) node450
theorem node452 : walk (pool.drop 9) 7 32767 full :=
  skip ⟨54,576,19876,tab5 54⟩ (pool.drop 10) 6 32767 full (by decide +kernel) node451
theorem node453 : walk (pool.drop 8) 7 32767 full :=
  skip ⟨57,3,28732,tab5 57⟩ (pool.drop 9) 6 32767 full (by decide +kernel) node452
theorem node454 : walk (pool.drop 7) 7 32767 full :=
  skip ⟨58,32,29122,tab5 58⟩ (pool.drop 8) 6 32767 full (by decide +kernel) node453
theorem node455 : walk (pool.drop 6) 7 32767 full :=
  both ⟨60,0,32257,tab5 60⟩ (pool.drop 7) 6 32767 full node416 node454
theorem node456 : walk (pool.drop 5) 7 32767 full :=
  skip ⟨31,26896,5871,tab5 31⟩ (pool.drop 6) 6 32767 full (by decide +kernel) node455
theorem node457 : walk (pool.drop 4) 7 32767 full :=
  skip ⟨47,5256,11127,tab5 47⟩ (pool.drop 5) 6 32767 full (by decide +kernel) node456
theorem node458 : walk (pool.drop 3) 7 32767 full :=
  skip ⟨55,580,19899,tab5 55⟩ (pool.drop 4) 6 32767 full (by decide +kernel) node457
theorem node459 : walk (pool.drop 2) 7 32767 full :=
  skip ⟨59,34,29149,tab5 59⟩ (pool.drop 3) 6 32767 full (by decide +kernel) node458
theorem node460 : walk (pool.drop 1) 7 32767 full :=
  skip ⟨61,1,32286,tab5 61⟩ (pool.drop 2) 6 32767 full (by decide +kernel) node459
theorem node461 : walk (pool.drop 0) 7 32767 full :=
  both ⟨62,0,32736,tab5 62⟩ (pool.drop 1) 6 32767 full node234 node460

theorem cover7 : ∀ S : Fam, S.card ≤ 7 → Real (· ∈ S) := sufficient node461
#print axioms cover7
end Words6
