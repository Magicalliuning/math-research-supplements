import sos_l2.Blk0_Rows

namespace Clone2.SOS.L2
open Clone2.SOS.Fast

private abbrev IE := IntTree.empty
private abbrev Z := IntTree.leaf
private abbrev B := IntTree.node
private abbrev P := Int.ofNat
private abbrev M := Int.negSucc

private noncomputable def _blk0_t79_s0 : IntTree :=
  B (B (B (B (B (B (B (B (B (B (B (Z (P 1175609410520906493504)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (B (IE) (B (B (IE) (B (B (IE) (B (Z (P 39881795368189294080)) (IE))) (IE))) (IE))) (IE)) (B (IE) (B (IE) (B (IE) (B (IE) (B (B (B (Z (M 20259718332647021567)) (IE)) (IE)) (IE)))))))) (B (B (IE) (B (IE) (B (B (IE) (B (IE) (B (IE) (B (B (Z (M 237228432042098437631)) (IE)) (IE))))) (IE)))) (IE))) (B (B (IE) (B (B (B (IE) (B (B (IE) (B (IE) (B (IE) (B (Z (P 61036536343859343360)) (IE))))) (B (IE) (B (B (IE) (B (Z (M 100814715334320145919)) (IE))) (IE))))) (B (IE) (B (B (IE) (B (B (IE) (B (Z (M 113384252312243700479)) (IE))) (IE))) (IE)))) (B (B (IE) (B (B (IE) (B (B (B (Z (M 145072543826089693439)) (IE)) (IE)) (IE))) (B (IE) (B (IE) (B (IE) (B (Z (P 165569080757564249856)) (IE))))))) (IE)))) (B (B (IE) (B (B (B (B (IE) (B (IE) (B (IE) (B (Z (M 823430913415124382719)) (IE))))) (IE)) (B (B (IE) (B (IE) (B (IE) (B (Z (P 41395661005449519360)) (IE))))) (IE))) (IE))) (B (B (B (IE) (B (IE) (B (IE) (B (B (B (Z (M 49351526369383967999)) (IE)) (IE)) (B (IE) (B (Z (M 46994076408422799359)) (IE))))))) (IE)) (IE))))
private noncomputable def _blk0_t79_s1 : IntTree :=
  B (B (B (B (IE) (B (IE) (B (B (B (IE) (B (B (B (Z (P 47297361666587917824)) (IE)) (IE)) (IE))) (IE)) (IE)))) (B (B (B (IE) (B (B (IE) (B (IE) (B (B (Z (M 118657012765130781695)) (IE)) (IE)))) (IE))) (IE)) (IE))) (B (B (B (IE) (B (B (B (IE) (B (B (B (Z (M 54121578142667438591)) (IE)) (IE)) (IE))) (IE)) (IE))) (B (B (IE) (B (B (B (IE) (B (IE) (B (Z (P 144203009335323158016)) (IE)))) (IE)) (IE))) (B (B (B (B (IE) (B (B (Z (P 481497136857878729472)) (IE)) (IE))) (IE)) (IE)) (B (B (B (IE) (B (B (Z (M 259770989880095231231)) (IE)) (IE))) (IE)) (IE))))) (B (IE) (B (B (IE) (B (IE) (B (B (IE) (B (B (Z (P 88641560685285342720)) (IE)) (IE))) (IE)))) (IE))))) (B (B (B (B (IE) (B (IE) (B (IE) (B (B (B (IE) (B (Z (M 86902310464138983167)) (IE))) (IE)) (IE))))) (IE)) (B (B (B (B (B (IE) (B (B (B (Z (M 3641608527231382239743)) (IE)) (IE)) (IE))) (IE)) (IE)) (B (B (IE) (B (IE) (B (B (B (Z (P 92744784437095567872)) (IE)) (IE)) (IE)))) (IE))) (B (B (B (B (IE) (B (B (IE) (B (Z (M 113381981013623049215)) (IE))) (IE))) (IE)) (IE)) (IE)))) (B (B (B (IE) (B (IE) (B (B (B (IE) (B (B (Z (P 271100760676293752064)) (IE)) (IE))) (IE)) (IE)))) (IE)) (B (IE) (B (IE) (B (IE) (B (B (IE) (B (IE) (B (IE) (B (Z (P 9206498805484727808)) (IE))))) (IE)))))))
private noncomputable def _blk0_t79_s2 : IntTree :=
  B (B (B (B (IE) (B (IE) (B (IE) (B (B (IE) (B (B (B (Z (P 180262177651626193152)) (IE)) (IE)) (IE))) (IE))))) (B (B (B (B (B (IE) (B (B (IE) (B (Z (P 17216112008560923648)) (IE))) (IE))) (IE)) (B (IE) (B (B (B (IE) (B (Z (P 340701683004699874560)) (IE))) (IE)) (IE)))) (B (IE) (B (B (IE) (B (IE) (B (IE) (B (Z (P 12459193355902351104)) (IE))))) (IE)))) (B (B (IE) (B (B (B (B (IE) (B (Z (P 384682308386315362560)) (IE))) (IE)) (IE)) (IE))) (IE)))) (B (B (B (IE) (B (IE) (B (IE) (B (IE) (B (B (B (Z (M 123316327886105265407)) (IE)) (IE)) (IE)))))) (IE)) (B (IE) (B (IE) (B (IE) (B (IE) (B (B (B (IE) (B (Z (P 163073314106260054272)) (IE))) (IE)) (IE)))))))) (B (B (B (IE) (B (B (B (IE) (B (IE) (B (B (B (Z (M 186204316933303156223)) (IE)) (IE)) (IE)))) (IE)) (IE))) (B (B (B (B (IE) (B (B (IE) (B (B (Z (M 422062753617067235327)) (IE)) (IE))) (IE))) (IE)) (IE)) (B (B (B (B (B (IE) (B (B (Z (P 961732927745580264192)) (IE)) (IE))) (IE)) (IE)) (IE)) (IE)))) (B (B (IE) (B (B (B (B (IE) (B (IE) (B (IE) (B (Z (M 77874304188742735103)) (IE))))) (IE)) (IE)) (IE))) (B (B (B (IE) (B (B (B (IE) (B (B (Z (M 1619604764036134900991)) (IE)) (IE))) (IE)) (IE))) (B (IE) (B (B (IE) (B (IE) (B (B (Z (M 169901247817955439359)) (IE)) (IE)))) (B (IE) (B (IE) (B (B (Z (M 450846181416477517055)) (IE)) (IE))))))) (IE))))
private noncomputable def _blk0_t79_s3 : IntTree :=
  B (B (B (B (B (B (IE) (B (IE) (B (IE) (B (B (B (Z (P 137341016386148028672)) (IE)) (IE)) (IE))))) (IE)) (B (IE) (B (B (B (IE) (B (B (IE) (B (Z (P 116873178993689990400)) (IE))) (IE))) (IE)) (IE)))) (IE)) (B (B (IE) (B (B (B (B (IE) (B (IE) (B (IE) (B (Z (M 777734461549774238975)) (IE))))) (B (IE) (B (IE) (B (IE) (B (Z (M 27891035965140058367)) (IE)))))) (IE)) (IE))) (IE))) (B (B (B (B (B (B (B (IE) (B (IE) (B (B (Z (P 615746368594258868736)) (IE)) (IE)))) (IE)) (B (B (IE) (B (B (B (Z (P 35216591710550685696)) (IE)) (IE)) (IE))) (B (B (IE) (B (B (Z (M 117250092729340733951)) (IE)) (IE))) (IE)))) (IE)) (IE)) (B (B (B (B (B (IE) (B (B (B (Z (P 6613740762704817408)) (IE)) (IE)) (IE))) (IE)) (IE)) (IE)) (IE))) (B (B (IE) (B (IE) (B (B (IE) (B (IE) (B (IE) (B (IE) (B (Z (M 691614167954448400127)) (IE)))))) (IE)))) (B (B (B (B (B (B (IE) (B (IE) (B (Z (P 210028404914538418944)) (IE)))) (IE)) (B (IE) (B (B (IE) (B (Z (P 442761763375748793600)) (IE))) (IE)))) (IE)) (IE)) (IE))))
noncomputable def blk0_t79 : IntTree :=
  B (B (_blk0_t79_s0) (_blk0_t79_s1)) (B (_blk0_t79_s2) (_blk0_t79_s3))


theorem hblk0_c79 :
    addChunkRows certD keys blk0_c79 blk0_p79 .empty =
      some (blk0_t79, blk0_p80) := by
  decide +kernel

end Clone2.SOS.L2
