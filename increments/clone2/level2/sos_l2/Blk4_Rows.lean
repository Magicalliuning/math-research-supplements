import sos_l2.Buckets

namespace Clone2.SOS.L2
open Clone2.SOS.Fast

private abbrev P := Int.ofNat
private abbrev M := Int.negSucc

private def r4_0 : FastRow := ⟨0,[],[17,54],1,3,[P 1808]⟩
private def r4_1 : FastRow := ⟨0,[],[53,18],1,3,[P 372]⟩
private def r4_2 : FastRow := ⟨0,[33],[54],1,3,[P 33913]⟩
private def r4_3 : FastRow := ⟨0,[5,34],[],1,3,[P 27946]⟩
private def r4_4 : FastRow := ⟨1,[],[17,54],1,3,[P 5969]⟩
private def r4_5 : FastRow := ⟨1,[1],[54],1,3,[P 4496173]⟩
private def r4_6 : FastRow := ⟨1,[5],[50],1,3,[P 1700]⟩
private def r4_7 : FastRow := ⟨1,[5],[54],1,3,[M 1122003]⟩
private def r4_8 : FastRow := ⟨1,[5],[58],1,3,[M 1458204]⟩
private def r4_9 : FastRow := ⟨1,[5],[58],2,3,[P 2422530]⟩
private def r4_10 : FastRow := ⟨1,[33],[54],1,3,[M 462636]⟩
private def r4_11 : FastRow := ⟨1,[5,34],[],1,3,[P 1780613]⟩
private def r4_12 : FastRow := ⟨1,[33,6],[],1,3,[P 1495356]⟩
private def r4_13 : FastRow := ⟨2,[],[17,54],1,3,[M 1495355]⟩
private def r4_14 : FastRow := ⟨2,[],[53,18],1,3,[M 1780612]⟩
private def r4_15 : FastRow := ⟨2,[1],[54],1,3,[M 1699]⟩
private def r4_16 : FastRow := ⟨2,[5],[18],1,3,[P 462637]⟩
private def r4_17 : FastRow := ⟨2,[5],[50],1,3,[M 4496172]⟩
private def r4_18 : FastRow := ⟨2,[5],[54],1,3,[P 1122004]⟩
private def r4_19 : FastRow := ⟨2,[5],[58],1,3,[P 1940368]⟩
private def r4_20 : FastRow := ⟨2,[5],[58],2,3,[M 976042]⟩
private def r4_21 : FastRow := ⟨2,[33,6],[],1,3,[M 5968]⟩
private def r4_22 : FastRow := ⟨3,[],[53,18],1,3,[M 27945]⟩
private def r4_23 : FastRow := ⟨3,[5],[18],1,3,[M 33912]⟩
private def r4_24 : FastRow := ⟨3,[5,34],[],1,3,[M 371]⟩
private def r4_25 : FastRow := ⟨3,[33,6],[],1,3,[M 1807]⟩

def blk4_c0 : List FastRow := [r4_0, r4_1, r4_2, r4_3, r4_4, r4_5, r4_6, r4_7, r4_8, r4_9, r4_10, r4_11, r4_12, r4_13, r4_14, r4_15]
def blk4_c1 : List FastRow := [r4_16, r4_17, r4_18, r4_19, r4_20, r4_21, r4_22]
def blk4_c2 : List FastRow := [r4_23, r4_24, r4_25]

def blk4_p0 : List FastRow := []
def blk4_p1 : List FastRow := blk4_c0.reverse ++ blk4_p0
def blk4_p2 : List FastRow := blk4_c1.reverse ++ blk4_p1
def blk4_p3 : List FastRow := blk4_c2.reverse ++ blk4_p2

def blk4_g0 : List FastRow := ((blk4_c0 ++ blk4_c1) ++ blk4_c2)
def blk4_rows : List FastRow := blk4_g0
def blk4 : FastBlock := ⟨1, blk4_rows⟩
theorem hblk4_valid : blk4.valid = true := by decide +kernel

end Clone2.SOS.L2
