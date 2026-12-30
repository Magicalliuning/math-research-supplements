import sos_l2.Blk0_Rows

namespace Clone2.SOS.L2
open Clone2.SOS.Fast

private abbrev IE := IntTree.empty
private abbrev Z := IntTree.leaf
private abbrev B := IntTree.node
private abbrev P := Int.ofNat
private abbrev M := Int.negSucc

private noncomputable def _blk0_t0_s0 : IntTree :=
  B (B (B (B (B (B (B (B (B (B (B (Z (P 4142073513934222008192)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (Z (M 15987671336794332671)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (Z (P 334049127218508361536)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (B (Z (P 21762858772244560896)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (B (Z (P 102617910662043946752)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)))) (B (B (B (B (B (B (B (B (B (B (Z (M 17715682873899657215)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (Z (P 32725166733013238784)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (Z (M 2191542560988975359)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (B (Z (P 19834055041536)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (B (Z (M 7772391417259961855)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))))
private noncomputable def _blk0_t0_s1 : IntTree :=
  B (B (B (B (B (B (B (B (B (B (B (Z (M 19875752148188302847)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (Z (P 5342056363538482176)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (Z (M 17610099344224263935)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (B (Z (M 223945299354273815807)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (B (Z (P 3771593828044278912)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)))) (B (B (B (B (B (B (B (B (B (B (Z (M 53230846465117034495)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (Z (P 48020645898964545408)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (Z (M 5864396129747509247)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (B (Z (P 8925055924953379968)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (B (Z (M 13955071193934573311)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))))
private noncomputable def _blk0_t0_s2 : IntTree :=
  B (B (B (B (IE) (B (B (B (B (B (B (B (Z (P 21915345781298904192)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (Z (M 8504282832145569791)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (B (Z (P 35907260489304261120)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (B (Z (P 546555693977729280)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)))) (B (B (B (B (B (B (B (B (B (B (Z (P 4756277505657696768)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (Z (M 2347414489930825727)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (Z (P 13239233703244832256)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (B (Z (M 23480733682943)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (B (Z (M 19687690927909822463)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))))
private noncomputable def _blk0_t0_s3 : IntTree :=
  B (B (B (B (B (B (B (B (B (B (B (Z (P 7490332004977861632)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (Z (P 534726457056361728)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (Z (P 2688290341776258048)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (B (Z (P 9917027520768)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (B (Z (P 3771593828044278912)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)))) (B (B (B (B (B (B (B (B (B (B (Z (M 892459278247546367)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (B (Z (M 11728792259495018495)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))) (B (B (B (B (B (B (B (B (B (Z (P 8925055924953379968)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (B (B (B (B (B (Z (M 12937370906879)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE))))
noncomputable def blk0_t0 : IntTree :=
  B (B (_blk0_t0_s0) (_blk0_t0_s1)) (B (_blk0_t0_s2) (_blk0_t0_s3))


theorem hblk0_c0 :
    addChunkRows certD keys blk0_c0 blk0_p0 .empty =
      some (blk0_t0, blk0_p1) := by
  decide +kernel

end Clone2.SOS.L2
