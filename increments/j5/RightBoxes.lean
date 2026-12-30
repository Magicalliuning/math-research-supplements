import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
/-! Exact Bernstein polynomial positivity identities for the right half
of the signed 1,7,1 arc (U171 / A171). Every identity is verified by `ring`
and every sign by `positivity`. Credit: Pei Li and Bang-Hai Wang,
https://zenodo.org/records/25471971, derivations-I/05-two-arcs.md. -/

noncomputable section
namespace Qutrit.U171

def rA (t : ℝ) : ℝ := 3/4 + 2*t
def rC (t : ℝ) : ℝ := 1/2 - 2*t
def rY (t : ℝ) : ℝ := 4*rA t - 4*(rA t)^2*(1-t) - (rC t)^2*t
def rZ (t : ℝ) : ℝ := (rY t)^2 - 32*(rA t)^2*(rC t)^2*t*(1-t)

def rTau (t w : ℝ) : ℝ := (1-6*t)*w/3
def rH (t w P : ℝ) : ℝ := 1 - 16*t/5 - (1-P)*rTau t w
def rQ1 (t w P : ℝ) : ℝ :=
  rH t w P - (1-P)^2*rTau t w*(1-rTau t w) -
    rH t w P*(1-P)*(1-rTau t w) - rH t w P*P*(1-t)
def rQ2 (t w P : ℝ) : ℝ :=
  (rH t w P - (1-P)^2*rTau t w*(1-rTau t w) - rH t w P*(1-P)*(1-rTau t w)) *
  (rH t w P - (1-P)^2*rTau t w*(1-rTau t w)) - (rH t w P)^2*P*(1-t)^2

set_option maxHeartbeats 2000000 in
theorem rboxY {t : ℝ} (ht : 0 ≤ t) (htu : t ≤ (1/5)) :
    0 ≤ rY t := by
  have htr := sub_nonneg.mpr htu
  have he : rY t =
      (375/4)*((1/5)-t)^3 +
      (925/4)*t*((1/5)-t)^2 +
      (685/4)*t^2*((1/5)-t) +
      (183/4)*t^3 := by
    unfold rY rA rC
    ring
  rw [he]
  positivity

set_option maxHeartbeats 2000000 in
theorem rboxZ0 {t : ℝ} (ht : 0 ≤ t) (htu : t ≤ (1/8)) :
    0 ≤ rZ t := by
  have htr := sub_nonneg.mpr htu
  have he : rZ t =
      147456*((1/8)-t)^6 +
      638976*t*((1/8)-t)^5 +
      1054720*t^2*((1/8)-t)^4 +
      830464*t^3*((1/8)-t)^3 +
      324352*t^4*((1/8)-t)^2 +
      62592*t^5*((1/8)-t) +
      6160*t^6 := by
    unfold rZ rY rA rC
    ring
  rw [he]
  positivity

set_option maxHeartbeats 2000000 in
theorem rboxZ1 {t : ℝ} (ht : (1/8) ≤ t) (htu : t ≤ (1/5)) :
    0 ≤ rZ t := by
  have htl := sub_nonneg.mpr ht
  have htr := sub_nonneg.mpr htu
  have he : rZ t =
      (96250000/729)*((1/5)-t)^6 +
      (112400000/243)*(t-(1/8))*((1/5)-t)^5 +
      (275360000/243)*(t-(1/8))^2*((1/5)-t)^4 +
      (1736576000/729)*(t-(1/8))^3*((1/5)-t)^3 +
      (710912000/243)*(t-(1/8))^4*((1/5)-t)^2 +
      (417382400/243)*(t-(1/8))^5*((1/5)-t) +
      (271335424/729)*(t-(1/8))^6 := by
    unfold rZ rY rA rC
    ring
  rw [he]
  positivity

set_option maxHeartbeats 8000000 in
theorem rboxQ1_0 {t w P : ℝ} (ht : 0 ≤ t) (htu : t ≤ (1/10)) (hw : 0 ≤ w) (hwu : w ≤ 1) (hP : (1/4) ≤ P) (hPu : P ≤ 1) :
    0 ≤ rQ1 t w P := by
  have htr := sub_nonneg.mpr htu
  have hwr := sub_nonneg.mpr hwu
  have hPl := sub_nonneg.mpr hP
  have hPr := sub_nonneg.mpr hPu
  have he : rQ1 t w P =
      ((1/10)-t)^2*(w*((100/9)*(1-P)^2 +
        (400/9)*(P-(1/4))*(1-P))) +
      t*((1/10)-t)*((1-w)*((40/9)*(1-P)^2 +
        (200/9)*(P-(1/4))*(1-P) +
        (160/9)*(P-(1/4))^2) +
      w*((14/3)*(1-P)^2 +
        (592/9)*(P-(1/4))*(1-P) +
        (160/9)*(P-(1/4))^2)) +
      t^2*((1-w)*((136/45)*(1-P)^2 +
        (136/9)*(P-(1/4))*(1-P) +
        (544/45)*(P-(1/4))^2) +
      w*((4/3)*(1-P)^2 +
        (1144/45)*(P-(1/4))*(1-P) +
        (544/45)*(P-(1/4))^2)) := by
    unfold rQ1 rH rTau
    ring
  rw [he]
  positivity

set_option maxHeartbeats 8000000 in
theorem rboxQ1_1 {t w P : ℝ} (ht : (1/10) ≤ t) (htu : t ≤ (1/6)) (hw : 0 ≤ w) (hwu : w ≤ 1) (hP : (1/4) ≤ P) (hPu : P ≤ 1) :
    0 ≤ rQ1 t w P := by
  have htl := sub_nonneg.mpr ht
  have htr := sub_nonneg.mpr htu
  have hwr := sub_nonneg.mpr hwu
  have hPl := sub_nonneg.mpr hP
  have hPr := sub_nonneg.mpr hPu
  have he : rQ1 t w P =
      ((1/6)-t)^2*((1-w)*((34/5)*(1-P)^2 +
        34*(P-(1/4))*(1-P) +
        (136/5)*(P-(1/4))^2) +
      w*(3*(1-P)^2 +
        (286/5)*(P-(1/4))*(1-P) +
        (136/5)*(P-(1/4))^2)) +
      (t-(1/10))*((1/6)-t)*((1-w)*(16*(1-P)^2 +
        80*(P-(1/4))*(1-P) +
        64*(P-(1/4))^2) +
      w*(3*(1-P)^2 +
        92*(P-(1/4))*(1-P) +
        64*(P-(1/4))^2)) +
      (t-(1/10))^2*((1-w)*((70/9)*(1-P)^2 +
        (350/9)*(P-(1/4))*(1-P) +
        (280/9)*(P-(1/4))^2) +
      w*((70/9)*(1-P)^2 +
        (350/9)*(P-(1/4))*(1-P) +
        (280/9)*(P-(1/4))^2)) := by
    unfold rQ1 rH rTau
    ring
  rw [he]
  positivity

set_option maxHeartbeats 8000000 in
theorem rboxQ2_0 {t w P : ℝ} (ht : 0 ≤ t) (htu : t ≤ (1/10)) (hw : 0 ≤ w) (hwu : w ≤ 1) (hP : (1/4) ≤ P) (hPu : P ≤ 1) :
    0 ≤ rQ2 t w P := by
  have htr := sub_nonneg.mpr htu
  have hwr := sub_nonneg.mpr hwu
  have hPl := sub_nonneg.mpr hP
  have hPr := sub_nonneg.mpr hPu
  have he : rQ2 t w P =
      ((1/10)-t)^4*(w*(1-w)^2*((10000/27)*(1-P)^3 +
        (80000/27)*(P-(1/4))*(1-P)^2 +
        (160000/27)*(P-(1/4))^2*(1-P)) +
      w^2*(1-w)*((20000/27)*(1-P)^3 +
        (160000/27)*(P-(1/4))*(1-P)^2 +
        (320000/27)*(P-(1/4))^2*(1-P)) +
      w^3*((10000/27)*(1-P)^3 +
        (80000/27)*(P-(1/4))*(1-P)^2 +
        (160000/27)*(P-(1/4))^2*(1-P))) +
      t*((1/10)-t)^3*((1-w)^3*((32000/27)*(1-P)^3 +
        (64000/9)*(P-(1/4))*(1-P)^2 +
        (32000/3)*(P-(1/4))^2*(1-P) +
        (128000/27)*(P-(1/4))^3) +
      w*(1-w)^2*((59600/27)*(1-P)^3 +
        (640000/27)*(P-(1/4))*(1-P)^2 +
        (1241600/27)*(P-(1/4))^2*(1-P) +
        (128000/9)*(P-(1/4))^3) +
      w^2*(1-w)*((14800/9)*(1-P)^3 +
        (712000/27)*(P-(1/4))*(1-P)^2 +
        (1619200/27)*(P-(1/4))^2*(1-P) +
        (128000/9)*(P-(1/4))^3) +
      w^3*((13600/27)*(1-P)^3 +
        (88000/9)*(P-(1/4))*(1-P)^2 +
        (665600/27)*(P-(1/4))^2*(1-P) +
        (128000/27)*(P-(1/4))^3)) +
      t^2*((1/10)-t)^2*((1-w)^3*((24640/9)*(1-P)^3 +
        (49280/3)*(P-(1/4))*(1-P)^2 +
        24640*(P-(1/4))^2*(1-P) +
        (98560/9)*(P-(1/4))^3) +
      w*(1-w)^2*((117104/27)*(1-P)^3 +
        (1229728/27)*(P-(1/4))*(1-P)^2 +
        (2308544/27)*(P-(1/4))^2*(1-P) +
        (98560/3)*(P-(1/4))^3) +
      w^2*(1-w)*((5612/3)*(1-P)^3 +
        (1142896/27)*(P-(1/4))*(1-P)^2 +
        (2621248/27)*(P-(1/4))^2*(1-P) +
        (98560/3)*(P-(1/4))^3) +
      w^3*((3484/27)*(1-P)^3 +
        (39632/3)*(P-(1/4))*(1-P)^2 +
        (977984/27)*(P-(1/4))^2*(1-P) +
        (98560/9)*(P-(1/4))^3)) +
      t^3*((1/10)-t)*((1-w)^3*((93568/45)*(1-P)^3 +
        (187136/15)*(P-(1/4))*(1-P)^2 +
        (93568/5)*(P-(1/4))^2*(1-P) +
        (374272/45)*(P-(1/4))^3) +
      w*(1-w)^2*((94672/27)*(1-P)^3 +
        (4490848/135)*(P-(1/4))*(1-P)^2 +
        (8116736/135)*(P-(1/4))^2*(1-P) +
        (374272/15)*(P-(1/4))^3) +
      w^2*(1-w)*((68656/45)*(1-P)^3 +
        (3965824/135)*(P-(1/4))*(1-P)^2 +
        (8654464/135)*(P-(1/4))^2*(1-P) +
        (374272/15)*(P-(1/4))^3) +
      w^3*((5632/135)*(1-P)^3 +
        (25760/3)*(P-(1/4))*(1-P)^2 +
        (3064064/135)*(P-(1/4))^2*(1-P) +
        (374272/45)*(P-(1/4))^3)) +
      t^4*((1-w)^3*((351424/675)*(1-P)^3 +
        (702848/225)*(P-(1/4))*(1-P)^2 +
        (351424/75)*(P-(1/4))^2*(1-P) +
        (1405696/675)*(P-(1/4))^3) +
      w*(1-w)^2*((74528/75)*(1-P)^3 +
        (1885504/225)*(P-(1/4))*(1-P)^2 +
        (3271616/225)*(P-(1/4))^2*(1-P) +
        (1405696/225)*(P-(1/4))^3) +
      w^2*(1-w)*((371632/675)*(1-P)^3 +
        (5017792/675)*(P-(1/4))*(1-P)^2 +
        (3380416/225)*(P-(1/4))^2*(1-P) +
        (1405696/225)*(P-(1/4))^3) +
      w^3*((15728/225)*(1-P)^3 +
        (1469824/675)*(P-(1/4))*(1-P)^2 +
        (1163072/225)*(P-(1/4))^2*(1-P) +
        (1405696/675)*(P-(1/4))^3)) := by
    unfold rQ2 rH rTau
    ring
  rw [he]
  positivity

set_option maxHeartbeats 8000000 in
theorem rboxQ2_1 {t w P : ℝ} (ht : (1/10) ≤ t) (htu : t ≤ (1/6)) (hw : 0 ≤ w) (hwu : w ≤ 1) (hP : (1/4) ≤ P) (hPu : P ≤ 1) :
    0 ≤ rQ2 t w P := by
  have htl := sub_nonneg.mpr ht
  have htr := sub_nonneg.mpr htu
  have hwr := sub_nonneg.mpr hwu
  have hPl := sub_nonneg.mpr hP
  have hPr := sub_nonneg.mpr hPu
  have he : rQ2 t w P =
      ((1/6)-t)^4*((1-w)^3*((65892/25)*(1-P)^3 +
        (395352/25)*(P-(1/4))*(1-P)^2 +
        (593028/25)*(P-(1/4))^2*(1-P) +
        (263568/25)*(P-(1/4))^3) +
      w*(1-w)^2*((125766/25)*(1-P)^3 +
        (1060596/25)*(P-(1/4))*(1-P)^2 +
        (1840284/25)*(P-(1/4))^2*(1-P) +
        (790704/25)*(P-(1/4))^3) +
      w^2*(1-w)*((69681/25)*(1-P)^3 +
        (940836/25)*(P-(1/4))*(1-P)^2 +
        (1901484/25)*(P-(1/4))^2*(1-P) +
        (790704/25)*(P-(1/4))^3) +
      w^3*((8847/25)*(1-P)^3 +
        (275592/25)*(P-(1/4))*(1-P)^2 +
        (654228/25)*(P-(1/4))^2*(1-P) +
        (263568/25)*(P-(1/4))^3)) +
      (t-(1/10))*((1/6)-t)^3*((1-w)^3*((52768/5)*(1-P)^3 +
        (316608/5)*(P-(1/4))*(1-P)^2 +
        (474912/5)*(P-(1/4))^2*(1-P) +
        (211072/5)*(P-(1/4))^3) +
      w*(1-w)^2*((108518/5)*(1-P)^3 +
        (852772/5)*(P-(1/4))*(1-P)^2 +
        287824*(P-(1/4))^2*(1-P) +
        (633216/5)*(P-(1/4))^3) +
      w^2*(1-w)*((67162/5)*(1-P)^3 +
        151744*(P-(1/4))*(1-P)^2 +
        (1453504/5)*(P-(1/4))^2*(1-P) +
        (633216/5)*(P-(1/4))^3) +
      w^3*((11092/5)*(1-P)^3 +
        (222556/5)*(P-(1/4))*(1-P)^2 +
        (489296/5)*(P-(1/4))^2*(1-P) +
        (211072/5)*(P-(1/4))^3)) +
      (t-(1/10))^2*((1/6)-t)^2*((1-w)^3*(15000*(1-P)^3 +
        90000*(P-(1/4))*(1-P)^2 +
        135000*(P-(1/4))^2*(1-P) +
        60000*(P-(1/4))^3) +
      w*(1-w)^2*((103298/3)*(1-P)^3 +
        (744556/3)*(P-(1/4))*(1-P)^2 +
        (1213928/3)*(P-(1/4))^2*(1-P) +
        180000*(P-(1/4))^3) +
      w^2*(1-w)*(24917*(1-P)^3 +
        (680212/3)*(P-(1/4))*(1-P)^2 +
        (1212856/3)*(P-(1/4))^2*(1-P) +
        180000*(P-(1/4))^3) +
      w^3*((16453/3)*(1-P)^3 +
        68552*(P-(1/4))*(1-P)^2 +
        (403928/3)*(P-(1/4))^2*(1-P) +
        60000*(P-(1/4))^3)) +
      (t-(1/10))^3*((1/6)-t)*((1-w)^3*((81760/9)*(1-P)^3 +
        (163520/3)*(P-(1/4))*(1-P)^2 +
        81760*(P-(1/4))^2*(1-P) +
        (327040/9)*(P-(1/4))^3) +
      w*(1-w)^2*((213850/9)*(1-P)^3 +
        (1404620/9)*(P-(1/4))*(1-P)^2 +
        (2200240/9)*(P-(1/4))^2*(1-P) +
        (327040/3)*(P-(1/4))^3) +
      w^2*(1-w)*((182420/9)*(1-P)^3 +
        (1337560/9)*(P-(1/4))*(1-P)^2 +
        (2192960/9)*(P-(1/4))^2*(1-P) +
        (327040/3)*(P-(1/4))^3) +
      w^3*((50330/9)*(1-P)^3 +
        (423500/9)*(P-(1/4))*(1-P)^2 +
        (728560/9)*(P-(1/4))^2*(1-P) +
        (327040/9)*(P-(1/4))^3)) +
      (t-(1/10))^4*((1-w)^3*((53900/27)*(1-P)^3 +
        (107800/9)*(P-(1/4))*(1-P)^2 +
        (53900/3)*(P-(1/4))^2*(1-P) +
        (215600/27)*(P-(1/4))^3) +
      w*(1-w)^2*((53900/9)*(1-P)^3 +
        (107800/3)*(P-(1/4))*(1-P)^2 +
        53900*(P-(1/4))^2*(1-P) +
        (215600/9)*(P-(1/4))^3) +
      w^2*(1-w)*((53900/9)*(1-P)^3 +
        (107800/3)*(P-(1/4))*(1-P)^2 +
        53900*(P-(1/4))^2*(1-P) +
        (215600/9)*(P-(1/4))^3) +
      w^3*((53900/27)*(1-P)^3 +
        (107800/9)*(P-(1/4))*(1-P)^2 +
        (53900/3)*(P-(1/4))^2*(1-P) +
        (215600/27)*(P-(1/4))^3)) := by
    unfold rQ2 rH rTau
    ring
  rw [he]
  positivity

set_option maxHeartbeats 2000000 in
theorem rboxY_pos {t : ℝ} (ht : 0 ≤ t) (htu : t ≤ (1/5)) :
    0 ≤ rY t - 1/10 := by
  have htr := sub_nonneg.mpr htu
  have he : rY t - 1/10 =
      (325/4)*((1/5)-t)^3 +
      (775/4)*t*((1/5)-t)^2 +
      (535/4)*t^2*((1/5)-t) +
      (133/4)*t^3 := by
    unfold rY rA rC
    ring
  rw [he]
  positivity

set_option maxHeartbeats 2000000 in
theorem rboxZ0_pos {t : ℝ} (ht : 0 ≤ t) (htu : t ≤ (1/8)) :
    0 ≤ rZ t - 1/100 := by
  have htr := sub_nonneg.mpr htu
  have he : rZ t - 1/100 =
      (3620864/25)*((1/8)-t)^6 +
      (15581184/25)*t*((1/8)-t)^5 +
      (5076992/5)*t^2*((1/8)-t)^4 +
      (3890176/5)*t^3*((1/8)-t)^3 +
      (1425152/5)*t^4*((1/8)-t)^2 +
      (1171584/25)*t^5*((1/8)-t) +
      (88464/25)*t^6 := by
    unfold rZ rY rA rC
    ring
  rw [he]
  positivity

set_option maxHeartbeats 2000000 in
theorem rboxZ1_pos {t : ℝ} (ht : (1/8) ≤ t) (htu : t ≤ (1/5)) :
    0 ≤ rZ t - 1/100 := by
  have htl := sub_nonneg.mpr ht
  have htr := sub_nonneg.mpr htu
  have he : rZ t - 1/100 =
      (18430000/243)*((1/5)-t)^6 +
      (10160000/81)*(t-(1/8))*((1/5)-t)^5 +
      (7840000/27)*(t-(1/8))^2*((1/5)-t)^4 +
      (305792000/243)*(t-(1/8))^3*((1/5)-t)^3 +
      (168704000/81)*(t-(1/8))^4*((1/5)-t)^2 +
      (37273600/27)*(t-(1/8))^5*((1/5)-t) +
      (76791808/243)*(t-(1/8))^6 := by
    unfold rZ rY rA rC
    ring
  rw [he]
  positivity

theorem rY_strict {t : ℝ} (ht : 0 ≤ t) (htu : t ≤ 1/5) : 0 < rY t := by
  linarith [rboxY_pos ht htu]

theorem rZ_strict {t : ℝ} (ht : 0 ≤ t) (htu : t ≤ 1/5) : 0 < rZ t := by
  rcases le_total t (1/8) with h|h
  · linarith [rboxZ0_pos ht h]
  · linarith [rboxZ1_pos h htu]

theorem rQ1_nonneg {t w P : ℝ} (ht : 0 ≤ t) (htu : t ≤ 1/6)
    (hw : 0 ≤ w) (hwu : w ≤ 1) (hP : 1/4 ≤ P) (hPu : P ≤ 1) : 0 ≤ rQ1 t w P := by
  rcases le_total t (1/10) with h|h
  · exact rboxQ1_0 ht h hw hwu hP hPu
  · exact rboxQ1_1 h htu hw hwu hP hPu

theorem rQ2_nonneg {t w P : ℝ} (ht : 0 ≤ t) (htu : t ≤ 1/6)
    (hw : 0 ≤ w) (hwu : w ≤ 1) (hP : 1/4 ≤ P) (hPu : P ≤ 1) : 0 ≤ rQ2 t w P := by
  rcases le_total t (1/10) with h|h
  · exact rboxQ2_0 ht h hw hwu hP hPu
  · exact rboxQ2_1 h htu hw hwu hP hPu

#print axioms rY_strict
#print axioms rZ_strict
#print axioms rQ1_nonneg
#print axioms rQ2_nonneg
end Qutrit.U171
