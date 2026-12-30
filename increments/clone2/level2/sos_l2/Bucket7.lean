import sos_l2.Tags

namespace Clone2.SOS.L2
open Clone2.SOS.Fast

private abbrev E := CertTree.empty
private abbrev C := CertTree.node
private abbrev KE := KeyTree.empty
private abbrev KN := KeyTree.node

noncomputable def cert_7 : CertTree :=
  C [] [] 534 1 252 (E) (E)

noncomputable def key_7 : KeyTree :=
  KN 0 534 1 (KE) (KE)

theorem hkey_7 : cert_7.toKeyTree = key_7 := by
  decide +kernel

theorem hcert_7 : checkCertTree 1 3 certD tagVT cert_7 = true := by
  decide +kernel


end Clone2.SOS.L2
