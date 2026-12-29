import sos_l1x1.Buckets

namespace Clone2.SOS.L1x1
open Clone2.SOS.Fast

private abbrev P := Int.ofNat
private abbrev M := Int.negSucc

private def r2_0 : FastRow := ⟨0,[33],[18],0,3,[M 40,P 42,P 28,P 47,P 88,P 75,M 115,M 139,M 63,M 81,M 11,P 486,P 440,M 133,M 55,P 80,P 16,P 22,P 0,P 0]⟩
private def r2_1 : FastRow := ⟨0,[33],[50],0,3,[M 41,P 44,P 1,P 25,P 2,P 9,P 82,P 121,P 70,P 8,P 75,M 544,M 626,P 294,M 105,M 113,P 147,M 152,P 5,P 4]⟩
private def r2_2 : FastRow := ⟨0,[33],[54],0,3,[P 10,M 11,M 23,M 24,P 67,P 234,M 25,M 48,P 244,M 379,M 21,M 284,M 68,M 178,M 87,P 171,M 162,P 74,P 2,P 6]⟩
private def r2_3 : FastRow := ⟨1,[1],[50],0,3,[P 16,P 12,M 68,P 77,P 1,P 5,P 108,M 71,P 22,P 32,P 142,M 114,P 185,M 52,P 1666,P 19,P 2253,P 1330,M 7304,P 4233]⟩
private def r2_4 : FastRow := ⟨1,[1],[54],0,3,[M 3,M 1,P 15,M 39,P 32,P 12,P 248,P 36,M 40,M 65,P 306,P 126,P 165,P 1,P 163,M 495,M 581,M 2061,M 22194,P 12739]⟩
private def r2_5 : FastRow := ⟨1,[5],[50],0,3,[P 1,M 3,M 71,P 54,P 110,M 60,P 12,M 101,M 9,P 196,M 28,M 297,M 10,M 431,M 630,P 1236,M 1470,M 968,M 7268,M 12638]⟩
private def r2_6 : FastRow := ⟨1,[5],[54],0,3,[M 12,P 0,M 19,M 80,M 14,M 43,P 77,M 223,M 308,M 276,M 175,M 149,M 107,P 184,M 139,P 698,P 959,P 366,M 7229,M 12630]⟩
private def r2_7 : FastRow := ⟨1,[5],[58],0,3,[P 3,P 3,P 42,P 34,M 31,P 31,P 97,P 146,P 142,P 12,M 427,P 94,P 173,P 154,P 759,M 148,P 25,M 528,M 14730,M 25224]⟩
private def r2_8 : FastRow := ⟨1,[33],[50],0,3,[P 15,P 19,M 52,P 40,M 121,P 31,P 22,M 124,P 86,M 53,P 73,P 50,P 317,P 816,M 1235,P 455,M 975,M 445,P 87,M 52]⟩
private def r2_9 : FastRow := ⟨1,[33],[54],0,3,[M 1,M 2,P 28,M 17,P 46,P 24,P 203,P 176,P 46,P 59,P 96,P 202,P 119,P 57,M 1221,P 2358,P 555,P 2127,P 394,M 166]⟩
private def r2_10 : FastRow := ⟨2,[1],[18],0,3,[M 14,P 19,M 52,M 39,M 121,M 30,P 22,P 125,P 86,M 53,M 72,M 49,P 317,M 815,M 1235,M 454,P 976,M 445,M 86,M 52]⟩
private def r2_11 : FastRow := ⟨2,[1],[50],0,3,[M 15,P 12,M 68,M 76,P 1,M 4,P 108,P 72,P 22,P 32,M 141,P 115,P 185,P 53,P 1666,M 18,M 2252,P 1330,P 7305,P 4233]⟩
private def r2_12 : FastRow := ⟨2,[1],[54],0,3,[M 0,M 3,M 71,M 53,P 110,P 61,P 12,P 102,M 9,P 196,P 29,P 298,M 10,P 432,M 630,M 1235,P 1471,M 968,P 7269,M 12638]⟩
private def r2_13 : FastRow := ⟨2,[5],[18],0,3,[P 2,M 2,P 28,P 18,P 46,M 23,P 203,M 175,P 46,P 59,M 95,M 201,P 119,M 56,M 1221,M 2357,M 554,P 2127,M 393,M 166]⟩
private def r2_14 : FastRow := ⟨2,[5],[50],0,3,[P 4,M 1,P 15,P 40,P 32,M 11,P 248,M 35,M 40,M 65,M 305,M 125,P 165,M 0,P 163,P 496,P 582,M 2061,P 22195,P 12739]⟩
private def r2_15 : FastRow := ⟨2,[5],[54],0,3,[P 13,P 0,M 19,P 81,M 14,P 44,P 77,P 224,M 308,M 276,P 176,P 150,M 107,M 183,M 139,M 697,M 958,P 366,P 7230,M 12630]⟩
private def r2_16 : FastRow := ⟨2,[5],[58],0,3,[P 3,M 2,M 41,P 34,P 32,P 31,M 96,P 146,M 141,M 11,M 427,P 94,M 172,P 154,M 758,M 148,P 25,P 529,M 14730,P 25225]⟩
private def r2_17 : FastRow := ⟨3,[1],[18],0,3,[P 42,P 44,P 1,M 24,P 2,M 8,P 82,M 120,P 70,P 8,M 74,P 545,M 626,M 293,M 105,P 114,M 146,M 152,M 4,P 4]⟩
private def r2_18 : FastRow := ⟨3,[5],[18],0,3,[M 9,M 11,M 23,P 25,P 67,M 233,M 25,P 49,P 244,M 379,P 22,P 285,M 68,P 179,M 87,M 170,P 163,P 74,M 1,P 6]⟩
private def r2_19 : FastRow := ⟨3,[33],[18],0,3,[P 41,P 42,P 28,M 46,P 88,M 74,M 115,P 140,M 63,M 81,P 12,M 485,P 440,P 134,M 55,M 79,M 15,P 22,P 0,P 0]⟩

def blk2_c0 : List FastRow := [r2_0, r2_1, r2_2, r2_3, r2_4, r2_5, r2_6, r2_7, r2_8, r2_9, r2_10, r2_11, r2_12, r2_13, r2_14, r2_15]
def blk2_c1 : List FastRow := [r2_16, r2_17, r2_18, r2_19]

def blk2_rows : List FastRow := blk2_c0 ++ blk2_c1
def blk2 : FastBlock := ⟨20, blk2_rows⟩
theorem hblk2_valid : blk2.valid = true := by decide +kernel

end Clone2.SOS.L1x1
