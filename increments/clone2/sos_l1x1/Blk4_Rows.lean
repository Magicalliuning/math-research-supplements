import sos_l1x1.Buckets

namespace Clone2.SOS.L1x1
open Clone2.SOS.Fast

private abbrev P := Int.ofNat
private abbrev M := Int.negSucc

private def r4_0 : FastRow := ⟨0,[33],[54],1,3,[M 75,P 104,M 53,M 9,P 89,P 45,M 40,P 145,M 106,M 71,M 307,P 36,P 98,P 4]⟩
private def r4_1 : FastRow := ⟨1,[1],[54],1,3,[P 27,P 20,M 78,M 43,M 99,P 4,M 254,M 78,M 201,M 40,P 136,M 833,M 2587,P 39]⟩
private def r4_2 : FastRow := ⟨1,[5],[50],1,3,[M 25,M 24,M 10,P 56,P 10,M 69,M 0,M 416,P 24,M 1477,P 58,P 467,M 306,M 10265]⟩
private def r4_3 : FastRow := ⟨1,[5],[54],1,3,[P 15,P 9,M 28,M 150,P 86,M 213,M 175,M 149,P 726,P 195,M 163,M 25,P 350,M 10284]⟩
private def r4_4 : FastRow := ⟨1,[5],[58],1,3,[M 0,P 8,M 0,M 47,M 1,P 207,P 159,M 632,M 206,P 616,M 261,M 92,P 210,M 20564]⟩
private def r4_5 : FastRow := ⟨1,[5],[58],2,3,[M 14,M 0,P 23,P 26,M 35,M 71,P 467,P 78,P 362,P 96,M 1110,M 153,M 1864,P 83]⟩
private def r4_6 : FastRow := ⟨1,[33],[54],1,3,[P 14,P 25,M 76,P 28,M 221,M 91,P 111,M 16,P 28,M 40,M 480,P 536,P 1807,M 27]⟩
private def r4_7 : FastRow := ⟨2,[1],[54],1,3,[M 25,P 24,M 11,P 25,M 48,M 42,P 277,M 272,P 370,P 306,P 1570,M 23,M 337,P 10253]⟩
private def r4_8 : FastRow := ⟨2,[5],[18],1,3,[P 14,M 26,M 74,P 189,P 121,M 56,P 53,M 92,P 39,P 251,M 152,M 1853,P 517,P 26]⟩
private def r4_9 : FastRow := ⟨2,[5],[50],1,3,[P 27,M 21,M 77,P 46,P 103,P 73,P 99,P 94,P 32,P 205,P 88,P 2646,M 668,M 26]⟩
private def r4_10 : FastRow := ⟨2,[5],[54],1,3,[P 15,M 8,M 28,M 156,P 81,M 166,P 360,M 67,M 639,M 211,P 60,M 338,P 296,P 10285]⟩
private def r4_11 : FastRow := ⟨2,[5],[58],1,3,[P 23,M 5,M 36,M 91,P 15,P 319,P 147,P 104,P 448,M 672,M 61,M 849,P 501,P 10314]⟩
private def r4_12 : FastRow := ⟨2,[5],[58],2,3,[P 8,P 3,M 11,M 10,M 14,M 6,P 215,P 532,M 51,M 176,P 729,M 495,M 8,M 30842]⟩
private def r4_13 : FastRow := ⟨3,[5],[18],1,3,[M 74,M 106,M 49,M 72,M 49,P 25,M 71,P 119,M 3,P 328,M 29,M 129,P 40,M 0]⟩

def blk4_c0 : List FastRow := [r4_0, r4_1, r4_2, r4_3, r4_4, r4_5, r4_6, r4_7, r4_8, r4_9, r4_10, r4_11, r4_12]
def blk4_c1 : List FastRow := [r4_13]

def blk4_rows : List FastRow := blk4_c0 ++ blk4_c1
def blk4 : FastBlock := ⟨14, blk4_rows⟩
theorem hblk4_valid : blk4.valid = true := by decide +kernel

end Clone2.SOS.L1x1
