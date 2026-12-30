import Reach
noncomputable section
namespace V13

/-- A certificate for a lower bound on the central radius, with maximum
walk length n+1. Coefficients are checked by real arithmetic in Lean. -/
def RadiusCert (n : ℕ) (q : ℝ) :=
  ∃ a b c : ℝ, Bound n a b c ∧ 0 < a ∧ a*q^2+c ≤ 1/3

theorem cert6 : RadiusCert 5 (4104/10000) := by
  have h1 : Bound 1 (2799/4000) (1/2) (250/2799) :=
    transfer (2799/1000) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (2436498711/2732000000) (933/2732) (250/2049) :=
    transfer (2611467/1000000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (1664128619613/1732000000000) (933/3464) (170750/1211967) :=
    transfer (2436498711/1000000000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (918369326348381007/932956000000000000) (870489/3731824) (108250/699717) :=
    transfer (2273253297363/1000000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bound 5 (164895722331154763427/166652000000000000000) (290163/1333216) (58309750/349844211) :=
    transfer (2120945326439679/1000000000000000) (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h5,by norm_num,by norm_num⟩

theorem cert7 : RadiusCert 6 (3981/10000) := by
  have h1 : Bound 1 (571/800) (1/2) (50/571) :=
    transfer (571/200) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (206131/224000) (19/56) (475/3997) :=
    transfer (10849/4000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (1442917/1440000) (19/72) (700/5139) :=
    transfer (206131/80000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (669719619/646400000) (361/1616) (8550/57671) :=
    transfer (3916489/1600000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bound 5 (7515742391/7168000000) (361/1792) (2525/15988) :=
    transfer (74413291/32000000) (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Bound 6 (188042386357/178880000000) (6859/35776) (53200/319189) :=
    transfer (1413852529/640000000) (by norm_num) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h6,by norm_num,by norm_num⟩

theorem cert8 : RadiusCert 7 (3893/10000) := by
  have h1 : Bound 1 (577/800) (1/2) (50/577) :=
    transfer (577/200) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (133495297/142400000) (481/1424) (12025/102706) :=
    transfer (277537/100000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (11881081433/11550000000) (481/1848) (17800/133287) :=
    transfer (133495297/50000000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (7134574849529127/6661100000000000) (231361/1065776) (5555550/38434547) :=
    transfer (64211237857/25000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bound 5 (2057321061913353587/1886800000000000000) (231361/1207552) (1665275/10886836) :=
    transfer (30885605409217/12500000000000) (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Bound 6 (33706382716887106907629/30702003125000000000000) (111284641/628777024) (907550800/5668817857) :=
    transfer (14855976201833377/6250000000000000) (by norm_num) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Bound 7 (70204178418914662475318017/63845512500000000000000000) (111284641/653778048) (491232050/2947108857) :=
    transfer (7145724553081854337/3125000000000000000) (by norm_num) h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h7,by norm_num,by norm_num⟩

theorem cert9 : RadiusCert 8 (3825/10000) := by
  have h1 : Bound 1 (727/1000) (1/2) (125/1454) :=
    transfer (727/250) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (6840343/7200000) (97/288) (12125/104688) :=
    transfer (70519/25000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (61563087/58750000) (97/376) (4500/34169) :=
    transfer (6840343/2500000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (3024957002489/2759000000000) (9409/44144) (569875/4011586) :=
    transfer (663513271/250000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bound 5 (177571412124833/158400000000000) (9409/50688) (344875/2303136) :=
    transfer (64360787287/25000000000) (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Bound 6 (59951494110754917/52920625000000000) (912673/5419072) (9603000/61557271) :=
    transfer (6242996366839/2500000000000) (by norm_num) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Bound 7 (51275483442827788759/45073000000000000000) (912673/5769344) (10584125/65536142) :=
    transfer (605570647583383/250000000000000) (by norm_num) h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Bound 8 (256817580478329458812231/225525600000000000000000) (88529281/577345536) (546510125/3279142224) :=
    transfer (58740352815588151/25000000000000000) (by norm_num) h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h8,by norm_num,by norm_num⟩

theorem cert10 : RadiusCert 9 (3772/10000) := by
  have h1 : Bound 1 (2921/4000) (1/2) (250/2921) :=
    transfer (2921/1000) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (10869041/11343750) (122/363) (122000/1060323) :=
    transfer (178181/62500) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (3945461883/3718750000) (61/238) (45375/347599) :=
    transfer (10869041/3906250) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (19251201943036/17277587890625) (14884/70769) (29036000/206716249) :=
    transfer (663011501/244140625) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bound 5 (2862160315770409/2503601074218750) (7442/41019) (17692250/119816499) :=
    transfer (80887403122/30517578125) (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Bound 6 (49383927064835057112/42614543914794921875) (1815848/11171147) (5004318000/32630920387) :=
    transfer (9868263180884/3814697265625) (by norm_num) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Bound 7 (1681157234082226997707/1440947532653808593750) (226981/1510943) (1396393375/8826929006) :=
    transfer (1203928108067848/476837158203125) (by norm_num) h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Bound 8 (108299957872513309314091904/92564067900180816650390625) (221533456/1552967361) (737340184000/4536217661481) :=
    transfer (146879229184277456/59604644775390625) (by norm_num) h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Bound 9 (6957008792426657077851465288/5941807188093662261962890625) (110766728/797495861) (388241840250/2329485409981) :=
    transfer (17919265960481849632/7450580596923828125) (by norm_num) h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h9,by norm_num,by norm_num⟩

theorem cert11 : RadiusCert 10 (3730/10000) := by
  have h1 : Bound 1 (367/500) (1/2) (125/1468) :=
    transfer (367/125) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (881167/912500) (49/146) (6125/53582) :=
    transfer (17983/6250) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (64325191/60000000) (49/192) (9125/70464) :=
    transfer (881167/312500) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (6347045901/5623046875) (2401/11516) (147000/1056593) :=
    transfer (43177183/15625000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bound 5 (6091048382993/5246875000000) (2401/13432) (359875/2464772) :=
    transfer (2115681967/781250000) (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Bound 6 (8528904284245793/7231796875000000) (117649/740536) (10283875/67944178) :=
    transfer (103668416383/39062500000) (by norm_num) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Bound 7 (470217440666932889/395250000000000000) (117649/809472) (11570875/74269056) :=
    transfer (5079752402767/1953125000000) (by norm_num) h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Bound 8 (19282643605607879427/16136724853515625000) (5764801/42301456) (154938000/970289647) :=
    transfer (248907867735583/97656250000000) (by norm_num) h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Bound 9 (32245568471153663220847/26934394531250000000000) (5764801/44129312) (330480125/2024432188) :=
    transfer (12196485519043567/4882812500000000) (by norm_num) h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Bound 10 (40383508061588330589872047/33715816894531250000000000) (282475249/2209599776) (8446626125/50682694862) :=
    transfer (597627790433134783/244140625000000000) (by norm_num) h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h10,by norm_num,by norm_num⟩

theorem cert12 : RadiusCert 11 (3695/10000) := by
  have h1 : Bound 1 (737/1000) (1/2) (125/1474) :=
    transfer (737/250) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (712154993/733000000) (983/2932) (122875/1080442) :=
    transfer (724471/250000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (522009609869/483000000000) (983/3864) (91625/711942) :=
    transfer (712154993/250000000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (332375259902961891/291539000000000000) (966289/4664624) (59348625/429728486) :=
    transfer (700048358119/250000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Bound 5 (200621844506935003603/170789000000000000000) (966289/5465248) (36442375/251742986) :=
    transfer (688147536030977/250000000000000) (by norm_num) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Bound 6 (113566042127668432023414517/95000837000000000000000000) (949862087/6080053568) (20985698375/140031233738) :=
    transfer (676449027918450391/250000000000000000) (by norm_num) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Bound 7 (63170749034807639254881653461/52303587000000000000000000000) (949862087/6694859136) (11875104625/77095487238) :=
    transfer (664949394443836734353/250000000000000000000) (by norm_num) h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Bound 8 (33606795593719588550092040486822979/27664216771000000000000000000000000) (933714431521/7082039493376) (6426803252625/40777055520454) :=
    transfer (653645254738291509868999/250000000000000000000000) (by norm_num) h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Bound 9 (1615925462736595073886399208022993737/1326210911000000000000000000000000000) (933714431521/7469219850752) (3458027096375/21503183710954) :=
    transfer (642533285407740554201226017/250000000000000000000000000) (by norm_num) h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Bound 10 (9057491767220172015736790920041714157719173/7424264387893000000000000000000000000000000) (917841286185143/7602446733202432) (162958165689125/994851427977662) :=
    transfer (631610219555808964779805174711/250000000000000000000000000000) (by norm_num) h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : Bound 11 (4609524158656154368755074762517345880424966309/3777184382643000000000000000000000000000000000) (917841286185143/7735673615652864) (928033048486625/5567569780015782) :=
    transfer (620872845823360212378548486740913/250000000000000000000000000000000) (by norm_num) h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h11,by norm_num,by norm_num⟩

end V13
