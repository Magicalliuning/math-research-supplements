import Init
namespace Rows

def fit (v t u h : Nat) : Bool :=
  let s := 1000000
  let n := v*v+t*t
  let m := 48*u^4*s^2+s^6-(32*u^6+18*u^2*s^4)
  decide (866026 ≤ u ∧ u ≤ s ∧ n*m^2 ≤ v^2*s^12 ∧ n*u^12 ≤ h^2*s^12)

-- k, three cosine overestimates, and three support overestimates.
def row (k i j l b p q : Nat) : Bool :=
  fit 1000 k i b && fit 2000 ((1000-2*k)+(2*k-1000)) j p &&
  fit 2000 (1000+2*k) l q

theorem support :
    fit 0 1000 965926 814 &&
    row   0 866026 902040 902040 422 1205 1205 &&
    row 160 878943 892032 910474 467 1065 1366 &&
    row 170 879716 891354 910951 471 1057 1376 &&
    row 190 881246 889979 911889 477 1041 1398 &&
    row 235 884615 886799 913919 493 1007 1447 &&
    row 320 890670 880483 917468 525 947 1543 &&
    row 500 902040 866026 923880 603 844 1759 &&
    row 625 908758 876202 927583 665 913 1918 := by decide +kernel

-- Upper bound the weighted integral on [1/3, b/1000].
-- q=3000 z, c=p+q is 1000 times the width intercept.
def j (x c : Nat) : Int :=
   let t : Int := x
   let g : Int := c
   6*3*g*3000*t^2 + 4*(3*g-12000)*t^3-12*t^4
def fee (b c h : Nat) : Bool :=
   decide (4*b ≤ c ∧ 81*1000*(j (3*b) c-j 1000 c) < 8*12*3000^4*(h:Int))

theorem integral :
    fee 422 2410 421 && fee 467 2431 630 &&
    fee 471 2433 640 && fee 477 2439 680 &&
    fee 493 2454 760 && fee 525 2490 940 &&
    fee 603 2603 1280 && fee 665 2831 2000 := by decide +kernel
#print axioms support
#print axioms integral
end Rows
