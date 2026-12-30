import sos_l2.Bucket0
import sos_l2.Bucket1
import sos_l2.Bucket2
import sos_l2.Bucket3
import sos_l2.Bucket4
import sos_l2.Bucket5
import sos_l2.Bucket6
import sos_l2.Bucket7
import sos_l2.Bucket8
import sos_l2.Bucket9
import sos_l2.Bucket10
import sos_l2.Bucket11
import sos_l2.Bucket12
import sos_l2.Bucket13
import sos_l2.Bucket14
import sos_l2.Bucket15

namespace Clone2.SOS.L2
open Clone2.SOS.Fast

noncomputable def certs : ℕ → CertTree
  | 0 => cert_0
  | 1 => cert_1
  | 2 => cert_2
  | 3 => cert_3
  | 4 => cert_4
  | 5 => cert_5
  | 6 => cert_6
  | 7 => cert_7
  | 8 => cert_8
  | 9 => cert_9
  | 10 => cert_10
  | 11 => cert_11
  | 12 => cert_12
  | 13 => cert_13
  | 14 => cert_14
  | _ => cert_15

noncomputable def keys : ℕ → KeyTree
  | 0 => key_0
  | 1 => key_1
  | 2 => key_2
  | 3 => key_3
  | 4 => key_4
  | 5 => key_5
  | 6 => key_6
  | 7 => key_7
  | 8 => key_8
  | 9 => key_9
  | 10 => key_10
  | 11 => key_11
  | 12 => key_12
  | 13 => key_13
  | 14 => key_14
  | _ => key_15

theorem hkeys : (fun i => (certs i).toKeyTree) = keys := by
  funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact hkey_0
  · exact hkey_1
  · exact hkey_2
  · exact hkey_3
  · exact hkey_4
  · exact hkey_5
  · exact hkey_6
  · exact hkey_7
  · exact hkey_8
  · exact hkey_9
  · exact hkey_10
  · exact hkey_11
  · exact hkey_12
  · exact hkey_13
  · exact hkey_14
  · exact hkey_15

theorem hcerts : ∀ x y : Fin 4, checkCertTree x.val y.val certD tagVT (certs (4 * x.val + y.val)) = true := by
  intro x y; fin_cases x <;> fin_cases y
  · exact hcert_0
  · exact hcert_1
  · exact hcert_2
  · exact hcert_3
  · exact hcert_4
  · exact hcert_5
  · exact hcert_6
  · exact hcert_7
  · exact hcert_8
  · exact hcert_9
  · exact hcert_10
  · exact hcert_11
  · exact hcert_12
  · exact hcert_13
  · exact hcert_14
  · exact hcert_15

private abbrev IE := IntTree.empty
private abbrev Z := IntTree.leaf
private abbrev B := IntTree.node
private abbrev P := Int.ofNat
private abbrev M := Int.negSucc

noncomputable def objT : IntTree :=
  B (B (B (B (B (B (B (B (B (B (B (B (B (Z (P 20000000000000000000000)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (IE) (B (B (IE) (B (B (B (B (B (IE) (B (B (B (Z (P 80000000000000000000000)) (IE)) (IE)) (IE))) (IE)) (IE)) (IE)) (IE))) (IE)))) (B (B (B (B (B (B (B (B (B (B (B (B (Z (P 20000000000000000000000)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (IE)) (B (B (IE) (B (IE) (B (IE) (B (B (B (B (IE) (B (B (IE) (Z (P 20000000000000000000000))) (IE))) (IE)) (IE)) (IE))))) (IE))) (B (B (IE) (B (B (IE) (B (B (B (B (IE) (B (IE) (B (IE) (B (Z (P 20000000000000000000000)) (IE))))) (IE)) (IE)) (IE))) (IE))) (IE)))


theorem hobj : evalFastObjS certD keys certScale = some objT := by
  decide +kernel

end Clone2.SOS.L2
