# Two checked steps of the strict-slack reduction

Liuning Peng with OpenAI Codex, 30 December 2026. Antigravity contributed to the earlier H1 adapter.

The two files have exactly the same content as the individual submissions in [PR 409570](https://github.com/lefttosolve2/open-math-agents/pull/409570). Their parent is [R2.H2.R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/e2a6c49786b58c4d2f4c95312df74a3c90408ee0/reductions/finance-monotone-count-vector-blocks.R2.H2.R1.H2.R1.lean), merged as [PR 407453](https://github.com/lefttosolve2/open-math-agents/pull/407453). The original integer conjecture is by [Ali Denewade](https://zenodo.org/records/24852671), with Lean statement by @SkylerIreland. These prove two steps of the reduction. The high-mean case with n < 2K remains open here.

* [H1.lean](H1.lean) uses [positive grouping and length repair](../twice.md) for c ≤ 2n.
* [H2.lean](H2.lean) uses [exchange bounds and pair reserves](../reserves.md) for 2K ≤ n. The proof also establishes the underlying theorem for 2K ≤ n+1.

The sources include credit to @Alex-Bouchet for the layer scan, pricing and pairing arguments. Both proofs incorporate the prescribed-sums theorem of Chen, Fu, Wang and Zhou. H2 also uses the irreducible pair bound of Sahs, Sissokho and Torf.

## Verification

[Checked file hashes and axiom lists](verification.txt). Use the official OMA repository at the linked parent revision with its matching toolchain. Place each file separately at `proofs/finance-monotone-count-vector-blocks.R2.H2.R1.H2.R1.H1.lean` or the corresponding H2 path. Run `tools/oma.sh check` on each full step ID. Both files define OMA.solution in separate modules. The author-side checks include the upstream type guard. The link to the PR records submission and does not claim an external verdict.
