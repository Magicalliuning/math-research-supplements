import sos_l1x1.Buckets

namespace Clone2.SOS.L1x1
open Clone2.SOS.Fast

private abbrev P := Int.ofNat
private abbrev M := Int.negSucc

private def r5_0 : FastRow := ⟨1,[5],[58],3,3,[M 576,M 1476]⟩
private def r5_1 : FastRow := ⟨2,[5],[58],3,3,[M 576,P 1477]⟩

def blk5_c0 : List FastRow := [r5_0, r5_1]

def blk5_rows : List FastRow := blk5_c0
def blk5 : FastBlock := ⟨2, blk5_rows⟩
theorem hblk5_valid : blk5.valid = true := by decide +kernel

end Clone2.SOS.L1x1
