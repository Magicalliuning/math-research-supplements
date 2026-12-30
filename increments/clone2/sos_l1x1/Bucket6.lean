import sos_l1x1.Tags

namespace Clone2.SOS.L1x1
open Clone2.SOS.Fast

private abbrev E := CertTree.empty
private abbrev C := CertTree.node
private abbrev KE := KeyTree.empty
private abbrev KN := KeyTree.node

noncomputable def cert_6 : CertTree :=
  C [] [] 1262 1 0 (E) (E)

noncomputable def key_6 : KeyTree :=
  KN 0 1262 1 (KE) (KE)

theorem hkey_6 : cert_6.toKeyTree = key_6 := by
  decide +kernel

theorem hcert_6 : checkCertTree 1 2 certD tagVT cert_6 = true := by
  decide +kernel

end Clone2.SOS.L1x1
