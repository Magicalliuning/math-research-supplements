import sos_l2.Tags

namespace Clone2.SOS.L2
open Clone2.SOS.Fast

private abbrev E := CertTree.empty
private abbrev C := CertTree.node
private abbrev KE := KeyTree.empty
private abbrev KN := KeyTree.node

noncomputable def cert_2 : CertTree :=
  C [] [] 534 1 72 (E) (E)

noncomputable def key_2 : KeyTree :=
  KN 0 534 1 (KE) (KE)

theorem hkey_2 : cert_2.toKeyTree = key_2 := by
  decide +kernel

theorem hcert_2 : checkCertTree 0 2 certD tagVT cert_2 = true := by
  decide +kernel


end Clone2.SOS.L2
