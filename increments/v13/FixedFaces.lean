import SupportRegion
namespace V13.Shell
set_option maxHeartbeats 900000

theorem region0 : boundOK (34661,100000,0) := by
  have h1 : Bound 1 (483438088249196275075374353079883/10240000000000000000000000000) (1/2) (640000000000000000000000000/483438088249196275075374353079883) :=
    transfer (483438088249196275075374353079883/2560000000000000000000000000) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (79106783657570257386938387/1582206560000000000000) (4000000/9888791) (10240000000000000000000000000000000/4780618216135857882198886224367169291453) :=
    transfer (79106783657570257386938387/640000000000000000000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (128005841441837096901061613/2417652480000000000000) (1000000/1888791) (3164413120000000000000000000000000/913113510142287681595891399728105291453) :=
    transfer (12944539068712959643/160000000000000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (4000767915503040357/44217208405) (16000000000000/8843441681) (38682439680000000000000000000000000000000/4275256539805898653751506970705048044803323) :=
    transfer (2118163373027/40000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region1 : boundOK (1000000000000000,-1000000000000000,0) := by
  have h1 : Bound 1 (250000000000000) (1/2) (1/4000000000000000) :=
    transfer (1000000000000000) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (1000000000000000/3) (1/3) (1/3000000000000000) :=
    transfer (1000000000000000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (375000000000000) (1/4) (3/8000000000000000) :=
    transfer (1000000000000000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (400000000000000) (1/5) (1/2500000000000000) :=
    transfer (1000000000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region2 : boundOK (1000000000000000,-715176050000000,-801011985700000) := by
  have h1 : Bound 1 (11207085078517441/40) (1/2) (5/22414170157034882) :=
    transfer (11207085078517441/10) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (10892297675690000000/29711) (10000/29711) (100000/332973704767831689551) :=
    transfer (1089229767569000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (3931638840538750000/9711) (2500/9711) (148555/435328012789931478204) :=
    transfer (1058635210000000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (199832958000000000000000/471183521) (100000000/471183521) (1942200000/5280593807442409310289761) :=
    transfer (1028900000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region3 : boundOK (1000000000000000,-215492928080000,-1197976947486176) := by
  have h1 : Bound 1 (5349848946078399883201/15625000) (1/2) (1953125/10699697892156799766402) :=
    transfer (5349848946078399883201/3906250) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (316501754997261584000/729551) (250000/729551) (976562500000/3902987648460442713189172751) :=
    transfer (158250877498630792/125) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (106722603827342302000/229551) (62500/229551) (1424904296875/4912252701684971086354691004) :=
    transfer (1170282585616000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (124163676798000000000000000/261795661601) (62500000000/261795661601) (448341796875000000/1400567244304007271838046920664801) :=
    transfer (1081796000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region4 : boundOK (1000000000000000,162278993920000,1329261894828032) := by
  have h1 : Bound 1 (779088717742209769472/1953125) (1/2) (1953125/12465419483875356311552) :=
    transfer (3116354870968839077888/1953125) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (22182356293554176000/44939) (15625/44939) (30517578125/140045871546468659321208832) :=
    transfer (177458850348433408/125) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (7095644535305728000/13689) (15625/54756) (87771484375/341278254629539505097670656) :=
    transfer (1263160201216000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (480785058000000000000000/921951221) (244140625/921951221) (417755126953125/1436563589179509320405677850624) :=
    transfer (1123904000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region5 : boundOK (1000000000000000,411946999195000,-1366373976662951) := by
  have h1 : Bound 1 (1766598785345141341225921/4000000000) (1/2) (250000000/1766598785345141341225921) :=
    transfer (1766598785345141341225921/1000000000) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (1532334026968213841000/2847119) (1000000/2847119) (1000000000000000/5029716967133073470289802971599) :=
    transfer (1532334026968213841/1000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (473025546709473269875/847119) (250000/847119) (355889875000000/1496519396442790787837960971599) :=
    transfer (1329134600161000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (1953254799678000000000000000/3494562600161) (1000000000000/3494562600161) (1694238000000000000000/6173490044756981427202509433091973281) :=
    transfer (1152881000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region6 : boundOK (1000000000000000,1045970438395000,-1317900515826401) := by
  have h1 : Bound 1 (2299013796613440187607041/4000000000) (1/2) (250000000/2299013796613440187607041) :=
    transfer (2299013796613440187607041/1000000000) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (1867051008285498881000/2768639) (1000000/2768639) (1000000000000000/6365139258842038427576170387199) :=
    transfer (1867051008285498881/1000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (524743580124812639875/768639) (250000/768639) (346079875000000/1767111665615158052362088387199) :=
    transfer (1516249912321000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (1892944175358000000000000000/2739917912321) (1000000000000/2739917912321) (1537278000000000000000/6299109082014273138678086353440252161) :=
    transfer (1231361000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region7 : boundOK (1000000000000000,1521469419520000,-1157750655156224) := by
  have h1 : Bound 1 (1377222994362728456192/1953125) (1/2) (1953125/22035567909803655299072) :=
    transfer (5508891977450913824768/1953125) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (34007185400827904000/42251) (15625/42251) (30517578125/232756194939278560010272768) :=
    transfer (272057483206623232/125) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (8869805856896512000/11001) (15625/44004) (82521484375/484826565151500023890182144) :=
    transfer (1679450116096000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (445518498000000000000000/519584501) (244140625/519584501) (335723876953125/1431167444583368155818041360384) :=
    transfer (1295936000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region8 : boundOK (1000000000000000,1621217789995000,1110526794194557) := by
  have h1 : Bound 1 (2947238947116396868884001/4000000000) (1/2) (250000000/2947238947116396868884001) :=
    transfer (2947238947116396868884001/1000000000) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (2249373170379368249000/2689751) (1000000/2689751) (1000000000000000/7927338905245275594477610573751) :=
    transfer (2249373170379368249/1000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (577204574703078968875/689751) (250000/689751) (336218875000000/2032861011012481856709608573751) :=
    transfer (1716752442001000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (1807491115998000000000000000/1993764442001) (1000000000000/1993764442001) (1379502000000000000000/5876100214841137751288173813361326001) :=
    transfer (1310249000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region9 : boundOK (1000000000000000,2143310546875000,-778961181640625) := by
  have h1 : Bound 1 (1914741241455078125/2048) (1/2) (128/1914741241455078125) :=
    transfer (1914741241455078125/512) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (172111572265625000/167) (64/167) (32768/319761787322998046875) :=
    transfer (21513946533203125/8) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (40368865966796875/39) (16/39) (10688/74674908416748046875) :=
    transfer (1933837890625000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (1388400000000000000/1021) (4096/5105) (2555904/9774754037628173828125) :=
    transfer (1390625000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region10 : boundOK (1000000000000000,2354966823595000,599280716838493) := by
  have h1 : Bound 1 (4139770653303212385948961/4000000000) (1/2) (250000000/4139770653303212385948961) :=
    transfer (4139770653303212385948961/1000000000) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (2902232566748535929000/2573591) (1000000/2573591) (1000000000000000/10654076495405267667566772488951) :=
    transfer (2902232566748535929/1000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (654542246796933008875/573591) (250000/573591) (321698875000000/2374535188798842895668850488951) :=
    transfer (2034642635281000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (1636350729438000000000000000/917734635281) (1000000000000/917734635281) (1147182000000000000000/3799210910656210716924551532415893041) :=
    transfer (1426409000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region11 : boundOK (1000000000000000,2547615981595000,-408859037699399) := by
  have h1 : Bound 1 (4556691360739865583149761/4000000000) (1/2) (250000000/4556691360739865583149761) :=
    transfer (4556691360739865583149761/1000000000) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (3118797734450891921000/2538959) (1000000/2538959) (1000000000000000/11569252540572728381128334038799) :=
    transfer (3118797734450891921/1000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (677470685034138509875/538959) (250000/538959) (317369875000000/2455869819092997214828812038799) :=
    transfer (2134640803681000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (1574882392638000000000000000/602148803681) (1000000000000/602148803681) (1077918000000000000000/2743806251613058071938374018011070241) :=
    transfer (1461041000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region12 : boundOK (1000000000000000,2756312011520000,-168946923168768) := by
  have h1 : Bound 1 (2480266396980214402592/1953125) (1/2) (1953125/39684262351683430441472) :=
    transfer (9921065587920857610368/1953125) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (211471199478217984000/156171) (62500/156171) (30517578125/387345683482797063467195232) :=
    transfer (422942398956435968/125) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (43997149993222752000/31171) (15625/31171) (305021484375/2473996283528648420582247424) :=
    transfer (2253793597696000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (5849487518000000000000000/932131241) (3906250000/932131241) (951263427734375/1155966897313882951767077288336) :=
    transfer (1501264000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem region13 : boundOK (1000000000000000,2777452592795000,142442793304551) := by
  have h1 : Bound 1 (5137446010110832811436481/4000000000) (1/2) (250000000/5137446010110832811436481) :=
    transfer (5137446010110832811436481/1000000000) (by norm_num) startBound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Bound 2 (3412404084772535761000/2494479) (1000000/2494479) (1000000000000000/12815251185855260120639261688399) :=
    transfer (3412404084772535761/1000) (by norm_num) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Bound 3 (706746230123933029875/494479) (250000/494479) (311809875000000/2540359165633594497766299688399) :=
    transfer (2266593481441000) (by norm_num) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Bound 4 (1488897037118000000000000000/200341481441) (1000000000000/200341481441) (988958000000000000000/1029243544488758910045455610811849121) :=
    transfer (1505521000000000) (by norm_num) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_,_,_,h4,by norm_num⟩

theorem validAll : ∀ l ∈ faces, boundOK l := by
  unfold faces
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨region0,region1,region2,region3,region4,region5,region6,region7,region8,region9,region10,region11,region12,region13⟩

end V13.Shell
#print axioms V13.Shell.validAll
