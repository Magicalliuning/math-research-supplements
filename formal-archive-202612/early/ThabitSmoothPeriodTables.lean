import ThabitCoefficientPeriods

/-! Lower bounds for the first 511 seed periods by certified powers of the small coefficient. -/
namespace ThabitSmoothPeriodTables
open ThabitCoefficientPeriods (certify)
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem linear36 : ∀ j : Fin 24, certify 3 (36+j.val) 100000 = true := by decide +kernel

private theorem linear60 : ∀ j : Fin 24, certify 3 (60+j.val) 100000 = true := by decide +kernel

private theorem linear84 : ∀ j : Fin 24, certify 3 (84+j.val) 100000 = true := by decide +kernel

private theorem linear108 : ∀ j : Fin 24, certify 3 (108+j.val) 100000 = true := by decide +kernel

private theorem linear132 : ∀ j : Fin 24, certify 3 (132+j.val) 100000 = true := by decide +kernel

private theorem linear156 : ∀ j : Fin 24, certify 3 (156+j.val) 100000 = true := by decide +kernel

private theorem linear180 : ∀ j : Fin 24, certify 3 (180+j.val) 100000 = true := by decide +kernel

private theorem linear204 : ∀ j : Fin 24, certify 3 (204+j.val) 100000 = true := by decide +kernel

private theorem linear228 : ∀ j : Fin 24, certify 3 (228+j.val) 100000 = true := by decide +kernel

private theorem linear252 : ∀ j : Fin 24, certify 3 (252+j.val) 100000 = true := by decide +kernel

private theorem linear276 : ∀ j : Fin 24, certify 3 (276+j.val) 100000 = true := by decide +kernel

private theorem linear300 : ∀ j : Fin 24, certify 3 (300+j.val) 100000 = true := by decide +kernel

private theorem linear324 : ∀ j : Fin 24, certify 3 (324+j.val) 100000 = true := by decide +kernel

private theorem linear348 : ∀ j : Fin 24, certify 3 (348+j.val) 100000 = true := by decide +kernel

private theorem linear372 : ∀ j : Fin 24, certify 3 (372+j.val) 100000 = true := by decide +kernel

private theorem linear396 : ∀ j : Fin 24, certify 3 (396+j.val) 100000 = true := by decide +kernel

private theorem linear420 : ∀ j : Fin 24, certify 3 (420+j.val) 100000 = true := by decide +kernel

private theorem linear444 : ∀ j : Fin 24, certify 3 (444+j.val) 100000 = true := by decide +kernel

private theorem linear468 : ∀ j : Fin 24, certify 3 (468+j.val) 100000 = true := by decide +kernel

private theorem linear492 : ∀ j : Fin 20, certify 3 (492+j.val) 100000 = true := by decide +kernel

theorem linear {j : ℕ} (lo : 36≤j) (hi : j<512) : certify 3 (j) 100000=true := by
  by_cases h36 : j<60
  · have h := linear36 ⟨j-36,by omega⟩
    simpa only [show 36+(j-36)=j by omega] using h
  by_cases h60 : j<84
  · have h := linear60 ⟨j-60,by omega⟩
    simpa only [show 60+(j-60)=j by omega] using h
  by_cases h84 : j<108
  · have h := linear84 ⟨j-84,by omega⟩
    simpa only [show 84+(j-84)=j by omega] using h
  by_cases h108 : j<132
  · have h := linear108 ⟨j-108,by omega⟩
    simpa only [show 108+(j-108)=j by omega] using h
  by_cases h132 : j<156
  · have h := linear132 ⟨j-132,by omega⟩
    simpa only [show 132+(j-132)=j by omega] using h
  by_cases h156 : j<180
  · have h := linear156 ⟨j-156,by omega⟩
    simpa only [show 156+(j-156)=j by omega] using h
  by_cases h180 : j<204
  · have h := linear180 ⟨j-180,by omega⟩
    simpa only [show 180+(j-180)=j by omega] using h
  by_cases h204 : j<228
  · have h := linear204 ⟨j-204,by omega⟩
    simpa only [show 204+(j-204)=j by omega] using h
  by_cases h228 : j<252
  · have h := linear228 ⟨j-228,by omega⟩
    simpa only [show 228+(j-228)=j by omega] using h
  by_cases h252 : j<276
  · have h := linear252 ⟨j-252,by omega⟩
    simpa only [show 252+(j-252)=j by omega] using h
  by_cases h276 : j<300
  · have h := linear276 ⟨j-276,by omega⟩
    simpa only [show 276+(j-276)=j by omega] using h
  by_cases h300 : j<324
  · have h := linear300 ⟨j-300,by omega⟩
    simpa only [show 300+(j-300)=j by omega] using h
  by_cases h324 : j<348
  · have h := linear324 ⟨j-324,by omega⟩
    simpa only [show 324+(j-324)=j by omega] using h
  by_cases h348 : j<372
  · have h := linear348 ⟨j-348,by omega⟩
    simpa only [show 348+(j-348)=j by omega] using h
  by_cases h372 : j<396
  · have h := linear372 ⟨j-372,by omega⟩
    simpa only [show 372+(j-372)=j by omega] using h
  by_cases h396 : j<420
  · have h := linear396 ⟨j-396,by omega⟩
    simpa only [show 396+(j-396)=j by omega] using h
  by_cases h420 : j<444
  · have h := linear420 ⟨j-420,by omega⟩
    simpa only [show 420+(j-420)=j by omega] using h
  by_cases h444 : j<468
  · have h := linear444 ⟨j-444,by omega⟩
    simpa only [show 444+(j-444)=j by omega] using h
  by_cases h468 : j<492
  · have h := linear468 ⟨j-468,by omega⟩
    simpa only [show 468+(j-468)=j by omega] using h
  have h := linear492 ⟨j-492,by omega⟩
  simpa only [show 492+(j-492)=j by omega] using h

private theorem quadratic10 : ∀ j : Fin 24, certify 9 (2*(10+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic34 : ∀ j : Fin 24, certify 9 (2*(34+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic58 : ∀ j : Fin 24, certify 9 (2*(58+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic82 : ∀ j : Fin 24, certify 9 (2*(82+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic106 : ∀ j : Fin 24, certify 9 (2*(106+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic130 : ∀ j : Fin 24, certify 9 (2*(130+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic154 : ∀ j : Fin 24, certify 9 (2*(154+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic178 : ∀ j : Fin 24, certify 9 (2*(178+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic202 : ∀ j : Fin 24, certify 9 (2*(202+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic226 : ∀ j : Fin 24, certify 9 (2*(226+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic250 : ∀ j : Fin 24, certify 9 (2*(250+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic274 : ∀ j : Fin 24, certify 9 (2*(274+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic298 : ∀ j : Fin 24, certify 9 (2*(298+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic322 : ∀ j : Fin 24, certify 9 (2*(322+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic346 : ∀ j : Fin 24, certify 9 (2*(346+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic370 : ∀ j : Fin 24, certify 9 (2*(370+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic394 : ∀ j : Fin 24, certify 9 (2*(394+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic418 : ∀ j : Fin 24, certify 9 (2*(418+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic442 : ∀ j : Fin 24, certify 9 (2*(442+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic466 : ∀ j : Fin 24, certify 9 (2*(466+j.val)-1) 100000 = true := by decide +kernel

private theorem quadratic490 : ∀ j : Fin 22, certify 9 (2*(490+j.val)-1) 100000 = true := by decide +kernel

theorem quadratic {j : ℕ} (lo : 10≤j) (hi : j<512) : certify 9 (2*j-1) 100000=true := by
  by_cases h10 : j<34
  · have h := quadratic10 ⟨j-10,by omega⟩
    simpa only [show 10+(j-10)=j by omega] using h
  by_cases h34 : j<58
  · have h := quadratic34 ⟨j-34,by omega⟩
    simpa only [show 34+(j-34)=j by omega] using h
  by_cases h58 : j<82
  · have h := quadratic58 ⟨j-58,by omega⟩
    simpa only [show 58+(j-58)=j by omega] using h
  by_cases h82 : j<106
  · have h := quadratic82 ⟨j-82,by omega⟩
    simpa only [show 82+(j-82)=j by omega] using h
  by_cases h106 : j<130
  · have h := quadratic106 ⟨j-106,by omega⟩
    simpa only [show 106+(j-106)=j by omega] using h
  by_cases h130 : j<154
  · have h := quadratic130 ⟨j-130,by omega⟩
    simpa only [show 130+(j-130)=j by omega] using h
  by_cases h154 : j<178
  · have h := quadratic154 ⟨j-154,by omega⟩
    simpa only [show 154+(j-154)=j by omega] using h
  by_cases h178 : j<202
  · have h := quadratic178 ⟨j-178,by omega⟩
    simpa only [show 178+(j-178)=j by omega] using h
  by_cases h202 : j<226
  · have h := quadratic202 ⟨j-202,by omega⟩
    simpa only [show 202+(j-202)=j by omega] using h
  by_cases h226 : j<250
  · have h := quadratic226 ⟨j-226,by omega⟩
    simpa only [show 226+(j-226)=j by omega] using h
  by_cases h250 : j<274
  · have h := quadratic250 ⟨j-250,by omega⟩
    simpa only [show 250+(j-250)=j by omega] using h
  by_cases h274 : j<298
  · have h := quadratic274 ⟨j-274,by omega⟩
    simpa only [show 274+(j-274)=j by omega] using h
  by_cases h298 : j<322
  · have h := quadratic298 ⟨j-298,by omega⟩
    simpa only [show 298+(j-298)=j by omega] using h
  by_cases h322 : j<346
  · have h := quadratic322 ⟨j-322,by omega⟩
    simpa only [show 322+(j-322)=j by omega] using h
  by_cases h346 : j<370
  · have h := quadratic346 ⟨j-346,by omega⟩
    simpa only [show 346+(j-346)=j by omega] using h
  by_cases h370 : j<394
  · have h := quadratic370 ⟨j-370,by omega⟩
    simpa only [show 370+(j-370)=j by omega] using h
  by_cases h394 : j<418
  · have h := quadratic394 ⟨j-394,by omega⟩
    simpa only [show 394+(j-394)=j by omega] using h
  by_cases h418 : j<442
  · have h := quadratic418 ⟨j-418,by omega⟩
    simpa only [show 418+(j-418)=j by omega] using h
  by_cases h442 : j<466
  · have h := quadratic442 ⟨j-442,by omega⟩
    simpa only [show 442+(j-442)=j by omega] using h
  by_cases h466 : j<490
  · have h := quadratic466 ⟨j-466,by omega⟩
    simpa only [show 466+(j-466)=j by omega] using h
  have h := quadratic490 ⟨j-490,by omega⟩
  simpa only [show 490+(j-490)=j by omega] using h

#print axioms linear
#print axioms quadratic
end ThabitSmoothPeriodTables
