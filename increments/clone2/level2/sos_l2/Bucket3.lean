import sos_l2.Tags

namespace Clone2.SOS.L2
open Clone2.SOS.Fast

private abbrev E := CertTree.empty
private abbrev C := CertTree.node
private abbrev KE := KeyTree.empty
private abbrev KN := KeyTree.node

noncomputable def cert_3 : CertTree :=
  C [] [] 3627 1 0 (E) (E)

noncomputable def key_3 : KeyTree :=
  KN 0 3627 1 (KE) (KE)

theorem hkey_3 : cert_3.toKeyTree = key_3 := by
  decide +kernel

theorem hcert_3 : checkCertTree 0 3 certD tagVT cert_3 = true := by
  decide +kernel


end Clone2.SOS.L2
