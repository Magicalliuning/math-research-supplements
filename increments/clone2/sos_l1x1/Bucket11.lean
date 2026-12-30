import sos_l1x1.Tags

namespace Clone2.SOS.L1x1
open Clone2.SOS.Fast

private abbrev E := CertTree.empty
private abbrev C := CertTree.node
private abbrev KE := KeyTree.empty
private abbrev KN := KeyTree.node

noncomputable def cert_11 : CertTree :=
  C [] [] 83 1 180 (E) (E)

noncomputable def key_11 : KeyTree :=
  KN 0 83 1 (KE) (KE)

theorem hkey_11 : cert_11.toKeyTree = key_11 := by
  decide +kernel

theorem hcert_11 : checkCertTree 2 3 certD tagVT cert_11 = true := by
  decide +kernel

end Clone2.SOS.L1x1
