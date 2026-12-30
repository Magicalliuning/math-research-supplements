import ThabitIntervalSieve

/-! A divisor certificate for every exponent in [191601, 196608] outside the explicit list.
The row products combine direct trial factors and independently verified additional factors. -/
namespace ThabitRange191601
open ThabitIntervalSieve

def remaining : List ℕ := [195796, 195904]

private def data : Array (ℕ × List ℕ) := #[
  (183424657014490871643043825596013875084084166795341255210288318844017179084765, []),
  (12130661062499549820893361383036006880314587729672583821683070531521033262285385405, []),
  (17955804985030323126917901100341032722978516933820492094280437815, []),
  (9903133733250503691230998481717288299570851101188554018510232855122526745, []),
  (173439734909690185327504018009871833290824552247785692573136130365, []),
  (2385564688066362177322437375070638683280151561690678165465769097591515, []),
  (155906940771309127533351169772816950389751707592282595536918438854249703765, []),
  (19071218849883016898795174061848868871865292264930178684976270385311597266253515, []),
  (323393077510545992123149217387498982672201650740969028295380208760062876502745, []),
  (1438745532455067090144771068420809361447698151678991079181774791650114034187165, []),
  (13178687467060784920783439923652930118296617663597126447424479050595, []),
  (10973668469025694340124930568106560129578481385713261977435940345638565, []),
  (315967756108905398564915993384881512051092910578727670078555, []),
  (293164908934701881007582438434526411236848309133807216904878932730895745, [195796, 195904]),
  (337691588357490333942489971380546748817257108976652824439555605679795, []),
  (531208460773165348153589892251605469709025298424413938445569126419766685135, [])]

private def checkRow (j : ℕ) : Bool :=
  let row := data[j]!
  rowTest (191601+313*j) 313 row && row.2.all remaining.contains

set_option exponentiation.threshold 400000
set_option maxRecDepth 65000
set_option maxHeartbeats 20000000

private theorem rows0 : ∀ t : Fin 8, checkRow (8*0+t.val)=true := by decide +kernel

private theorem rows1 : ∀ t : Fin 8, checkRow (8*1+t.val)=true := by decide +kernel

private theorem row_checked (j : ℕ) (hj : j<16) : checkRow j=true := by
  let t : Fin 8 := ⟨j%8,Nat.mod_lt _ (by decide)⟩
  have e : 8*(j/8)+t.val=j := by dsimp [t]; omega
  have lim : j/8<2 := by omega
  generalize hjj : j/8=u at e lim
  interval_cases u
  · rw [←e]; exact rows0 t
  · rw [←e]; exact rows1 t

/-- A prime triple in this interval must occur in the retained list. -/
theorem candidates {n : ℕ} (lo : 191601 ≤ n) (hi : n ≤ 196608) (hp : Triple n) : n ∈ remaining := by
  let j := (n-191601)/313
  have hj : j<16 := by dsimp [j]; omega
  have h := row_checked j hj
  unfold checkRow at h; rw [Bool.and_eq_true] at h
  have hm := row_sound (data:=data[j]!) h.1 (by omega) (n:=n) (by dsimp [j];omega) (by dsimp [j];omega) hp
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h.2 n hm)

#print axioms candidates
end ThabitRange191601
