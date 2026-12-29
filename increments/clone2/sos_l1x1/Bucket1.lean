import sos_l1x1.Tags

namespace Clone2.SOS.L1x1
open Clone2.SOS.Fast

private abbrev E := CertTree.empty
private abbrev C := CertTree.node
private abbrev KE := KeyTree.empty
private abbrev KN := KeyTree.node

noncomputable def cert_1 : CertTree :=
  C [] [] 83 1 0 (E) (E)

noncomputable def key_1 : KeyTree :=
  KN 0 83 1 (KE) (KE)

theorem hkey_1 : cert_1.toKeyTree = key_1 := by
  decide +kernel

theorem hcert_1 : checkCertTree 0 1 certD tagVT cert_1 = true := by
  decide +kernel

end Clone2.SOS.L1x1
