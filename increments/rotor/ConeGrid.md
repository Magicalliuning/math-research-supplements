# Compact balance certificates and an integer linear system for A402155

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0.

## Geometry for signed tables

Take a compact signed table $z$ with zero values on and below the floor and the interior balance equations in [Readout.lean](Readout.lean). No chronology or last-exit forest is required. In [Cone.lean](Cone.lean) the theorems `RotorCone.nonnegative`, `supply`, `southeast` and `footprint` give the following statements.

* All entries are nonnegative.
* If $z(x,y)>0$ and $y\ge2$, both $z(x,y-1)$ and $z(x+1,y-1)$ are positive.
* If $z(x,y)>0$ and $y\ge1$, both $c(n,x)$ and $c(n,x+y-1)$ are positive in the original process.

The southeast property for the actual trajectory is due to [@kamn](https://github.com/lefttosolve2/open-math-agents/blob/2297210169477f398f5c13ab96d9801c164cf052/proofs/oeis-a402155.R1.H3.lean). The signed extension uses a maximum argument. An occupied row segment ending at $x$ must receive a northward step from below if the next column is empty. Otherwise the maximum on and above that segment would have an equal predecessor in one direction fixed by the maximum modulo four. An extremal choice in that direction gives a contradiction. From the first north contribution the east contributions propagate across the segment one level lower.

## Integer linear equations

[LinearGrid.lean](LinearGrid.lean) gives an exact local change of variables for bounded tables. At each site write $v$ for the north count, $d$ for south minus north, $a$ for east minus north, and $b$ for north minus west. Write $E p$ and $W p$ for the east and west neighbors. Set $t(p)=a(p)+b(E p)$. Then $0\le d\le1$ and $0\le t(p)\le1+d(p)-d(E p)$. The divergence equation is linear,

$$4v(p)-\sum_{q\sim p}v(q)+d(p)-d(p+(0,1))+t(p)-t(W p)=n\mathbf{1}_{p=(0,1)}.$$

For the converse take $a(p)=\min(d(p),t(p))$ and $b(p)=t(W p)-a(W p)$. The recovered stack length is $4v+d+a-b$. Theorem `right_inverse` checks all three fields simultaneously. For any finite upper support region, allowing the extra west column for $t$, `decode` and `read` show that every feasible solution has bottom response $v(m,1)+d(m,1)=c(n,m)$ for all integers $m$. The forward statement `encode` takes the support and stack bound as hypotheses.

These results concern the actual [OEIS A402155](https://oeis.org/A402155) via the common boundary count. They do not establish bounded discrepancy. See [Ferudun's notes](https://oeis.org/A402155/a402155.txt) for stack order and complete totals.

## Independent checked adapter

[ArchivedDigitStep.lean](ArchivedDigitStep.lean) preserves the exact verified step file for R1.H4.R2.H2 assembled during the Gemini handoff from our previously published Readout and Reverse arguments with @kamn's stack lemmas. This is an alternate implementation of an already covered result. The [upstream file](https://github.com/lefttosolve2/open-math-agents/blob/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/proofs/oeis-a402155.R1.H4.R2.H2.lean) is a different proof. We did not resubmit this target. For the adapter use the upstream project and the parent [reduction](https://github.com/lefttosolve2/open-math-agents/pull/400170).

## Reproduction

Use the published `build_work.py` to assemble WorkCheck.lean. In a Lean 4.33.1 project with matching Mathlib run
```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in WorkCheck Cone LinearGrid; do lean -j1 -o "$m.olean" "$m.lean"; done'
```
[ConeGrid.txt](ConeGrid.txt) lists the individual local checks. WorkCheck was reused from a clean build with the verified source hash. The new modules have no dependency on the unfinished dipole estimates.
