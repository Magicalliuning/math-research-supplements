#!/usr/bin/env bash
# Requires Lean 4.33.1, leanchecker and a populated Mathlib LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:?Set LEAN_PATH to Mathlib and its dependencies}"
export LEAN_NUM_THREADS=1
lean --version
modules=(Qutrit Faces Pencil Directions Rank Eight Design Singular Hull Dual Witness Spectral Slices Purity Contact Tangent Interval Normals Prefix Mesh Interpolate Grid PhasePairs Orthogonal PositiveRay Inner Gershgorin Clipped Relaxed Examples Arc Angle Weights MixedAngle Cross Payment Geometry GramMark BasisChange MatrixCross Control DomLift Projections Contraction LowerAngle TwoRows RankMark Unscaled ConeImage OperatorDual Feasibility Multipliers Primal WeakSplit StrongPair ThreeEdges EffectBudget EffectCore EffectEdge RowDirections WickThree WickFunctional WickBlocks WickTraces WickSums WickSwitch WickInequality)
if [[ ${1:-} = --m1 ]]; then
  base="${BASE_Z2:-../../two-qutrits/lean/BaseZ2.lean}"
  echo 'e919510a3d38978144f6b734f5501dba8d3d9ead6101bdfe1350a8cba686781d  '"$base" | sha256sum -c -
  cp "$base" "$out/BaseZ2.lean"
  modules=(FirstSixChecker FirstSixCert Qutrit Faces Pencil Directions Rank Eight Design Singular CasesCoverage WickThree WickFunctional WickBlocks WickTraces WickSums WickSwitch WickInequality FourthWick FourthGaussian SixForms BaseZ2 Hull Dual Witness Spectral Slices PhasePairs Orthogonal GramMark BasisChange Angle Weights Cross MixedAngle Payment Geometry MatrixCross Control WickEnergy DomLift Projections Contraction LowerAngle TwoRows RankMark Unscaled ConeImage OperatorDual Feasibility Multipliers Primal WeakSplit StrongPair ThreeEdges Assemble Prepare PositiveRay Purity Inner Contact Tangent Interval Normals Prefix Gershgorin Mesh Interpolate Grid Clipped Relaxed Examples RankTwo Arc FullArc WickRow WickDiagonal CubicScalar WickRotate Marginal Schmidt PartialRay EffectBudget EffectCore EffectEdge RowDirections EffectBlocks AllEffects EffectSpectra TailSix NegativeTriple ScalarLimit CubicObstruction CubicWitness SchmidtBound Hildebrand MomentLimit JointLimit Physical Mixture TopPencil PositiveTest CubeTail PartnerExclusion Shrink JointCompact RayOrder MatrixCut Relative LocalLift Vanishing JointContact Variance FourthMarginals SixKernel SixSpikes TwoPhaseBlock ThreeLargest SegreChain SegreSection ProductKernel SandwichCone SandwichDual SandwichEquality Spanning Exposure Hessian ZeroCross ZeroSum ExposedBound Completions FlagChoice TailGate EffectPairing UniformEffects TailSplit NegativeIndex FirstSix RayMinimum OneDirection TwoDirections ResidualCone CostCone BudgetBoxes BudgetDomains BudgetSplit BudgetParameters BudgetInterior BudgetPhysical Deficit DeficitCone FiberBound WeakEdge DeficitBlocks ChannelBounds ChannelEnergy ChannelTest RowTransport AdaptRows NeutralPencil NeutralReal NeutralComplex BalancedRow BalancedPair FiveTail Arc711 RowBounds)
elif [[ ${1:-} = --three ]]; then
  base="${BASE_Z2:-../../two-qutrits/lean/BaseZ2.lean}"
  echo 'e919510a3d38978144f6b734f5501dba8d3d9ead6101bdfe1350a8cba686781d  '"$base" | sha256sum -c -
  cp "$base" "$out/BaseZ2.lean"
  modules=(Qutrit Design Hull Faces Pencil Directions Rank Eight Singular Dual Witness Spectral Slices PhasePairs BaseZ2 Orthogonal WickThree WickFunctional WickBlocks WickTraces WickSums WickSwitch WickInequality GramMark BasisChange Angle Weights Cross MixedAngle Payment Geometry MatrixCross Control WickEnergy DomLift Projections Contraction LowerAngle TwoRows RankMark Unscaled ConeImage OperatorDual Feasibility Multipliers Primal WeakSplit StrongPair ThreeEdges Assemble Prepare PositiveRay Purity Inner Contact Tangent Interval Normals Prefix Gershgorin Mesh Interpolate Grid Clipped Relaxed Examples RankTwo Arc FullArc WickRow WickDiagonal CubicScalar WickRotate Marginal Schmidt TwoPhaseBlock ThreeLargest)
elif [[ ${1:-} = --fourth ]]; then
  base="${BASE_Z2:-../../two-qutrits/lean/BaseZ2.lean}"
  echo 'e919510a3d38978144f6b734f5501dba8d3d9ead6101bdfe1350a8cba686781d  '"$base" | sha256sum -c -
  cp "$base" "$out/BaseZ2.lean"
  modules=(WickThree WickFunctional WickBlocks WickTraces WickSums WickSwitch WickInequality FourthWick FourthGaussian BaseZ2 Qutrit Design Hull Faces Pencil Directions Rank Eight Singular Dual Witness Spectral Slices PhasePairs Orthogonal GramMark BasisChange Angle Weights Cross MixedAngle Payment Geometry MatrixCross Control WickEnergy DomLift Projections Contraction LowerAngle TwoRows RankMark Unscaled ConeImage OperatorDual Feasibility Multipliers Primal WeakSplit StrongPair ThreeEdges Assemble Prepare PositiveRay Purity Inner Contact Tangent Interval Normals Prefix Gershgorin Mesh Interpolate Grid Clipped Relaxed Examples RankTwo Arc FullArc WickRow WickDiagonal CubicScalar WickRotate Marginal Schmidt PartialRay EffectBudget EffectCore EffectEdge RowDirections EffectBlocks AllEffects EffectSpectra TailSix NegativeTriple ScalarLimit CubicObstruction CubicWitness SchmidtBound Hildebrand MomentLimit JointLimit Physical Mixture TopPencil PositiveTest CubeTail PartnerExclusion Shrink JointCompact RayOrder MatrixCut Relative LocalLift Vanishing JointContact FourthMarginals)
elif [[ ${1:-} = --u171 ]]; then
  base="${BASE_Z2:-../../two-qutrits/lean/BaseZ2.lean}"
  echo 'e919510a3d38978144f6b734f5501dba8d3d9ead6101bdfe1350a8cba686781d  '"$base" | sha256sum -c -
  cp "$base" "$out/BaseZ2.lean"
  modules=(GramMark BasisChange Angle Weights Cross MixedAngle Payment Geometry MatrixCross Control DomLift Projections Contraction LowerAngle TwoRows RankMark Unscaled ConeImage OperatorDual Feasibility WeakSplit RayMinimum OneDirection TwoDirections BaseZ2 Qutrit Design Hull Faces Pencil Directions Rank Eight Singular Dual Witness Spectral Slices PhasePairs Orthogonal WickThree WickFunctional WickBlocks WickTraces WickSums WickSwitch WickInequality WickEnergy Multipliers Primal StrongPair ThreeEdges Assemble Prepare PositiveRay Purity Inner Contact Tangent Interval Normals Prefix Gershgorin Mesh Interpolate Grid Clipped Relaxed Examples RankTwo Arc FullArc WickRow WickDiagonal CubicScalar WickRotate Marginal Schmidt PartialRay EffectBudget EffectCore EffectEdge RowDirections EffectBlocks AllEffects EffectSpectra TailSix NegativeTriple ScalarLimit CubicObstruction CubicWitness SchmidtBound Hildebrand MomentLimit JointLimit Physical Mixture Shrink JointCompact RayOrder MatrixCut SandwichCone SandwichDual SandwichEquality ResidualCone CostCone BudgetBoxes BudgetDomains BudgetSplit BudgetParameters BudgetInterior BudgetPhysical Deficit DeficitCone FiberBound WeakEdge DeficitBlocks ChannelBounds ChannelEnergy ChannelTest RowTransport AdaptRows NeutralPencil NeutralReal NeutralComplex BalancedRow BalancedPair HollowTwo LeftBoxes LeftDomains LeftBudget LeftTransfer LeftPhysical SignedPlan SignedRows SignedWeak CompletePair SignedLeft RightBoxes RightTakagi RightEdges RightArc)
elif [[ ${1:-} = --left ]]; then
  modules=(Angle BudgetBoxes BudgetDomains BudgetSplit BudgetParameters BudgetInterior BudgetPhysical LeftBoxes LeftDomains LeftBudget LeftTransfer LeftPhysical SignedPlan)
elif [[ ${1:-} = --budget ]]; then
  modules=(Angle GramMark NeutralPencil NeutralReal NeutralComplex BalancedRow BudgetBoxes BudgetDomains BudgetSplit BudgetParameters BudgetInterior BudgetPhysical)
elif [[ ${1:-} = --wick ]]; then
  modules=(WickThree WickFunctional WickBlocks WickTraces WickSums WickSwitch WickInequality)
elif [[ ${1:-} = --angles ]]; then
  modules=(Angle Weights MixedAngle Cross Payment Geometry GramMark BasisChange MatrixCross Control DomLift Projections Contraction LowerAngle TwoRows RankMark Unscaled ConeImage OperatorDual Feasibility Multipliers Primal WeakSplit StrongPair ThreeEdges)
elif [[ ${1:-} != --core ]]; then
  base="${BASE_Z2:-../../two-qutrits/lean/BaseZ2.lean}"
  echo 'e919510a3d38978144f6b734f5501dba8d3d9ead6101bdfe1350a8cba686781d  '"$base" | sha256sum -c -
  cp "$base" "$out/BaseZ2.lean"
  modules+=(BaseZ2 RankTwo PairExclusion Assemble Prepare FullArc EffectBlocks AllEffects EffectSpectra TailSix NegativeTriple ScalarLimit CubicScalar CubicObstruction WickEnergy WickRow WickDiagonal WickRotate Marginal CubicWitness MomentLimit Schmidt PartialRay SchmidtBound JointLimit Hildebrand Physical Mixture TopPencil PositiveTest CubeTail PartnerExclusion Completions FlagChoice TailGate EffectPairing UniformEffects TailSplit SignProbe PolynomialFrame OpenPencil OpenFailure RationalTrial GaussFrame RationalTests RationalMesh RationalCross RationalChecker ReadyFrame RationalFilter RationalState Shrink JointCompact RayOrder MatrixCut LocalLift Vanishing Relative JointContact SandwichCone SandwichDual SandwichEquality Spanning Exposure Hessian ZeroCross ZeroSum ExposedBound SegreChain SegreSection ProductKernel NegativeIndex FiveTail FivePencil FourthGap NeutralPencil NeutralReal NeutralComplex BalancedRow BudgetBoxes BudgetDomains BudgetSplit BudgetParameters BudgetInterior BudgetPhysical RayMinimum OneDirection TwoDirections ResidualCone CostCone Deficit DeficitCone FiberBound WeakEdge DeficitBlocks ChannelBounds ChannelEnergy ChannelTest RowTransport AdaptRows BalancedPair Arc711 TopTwo LeftBoxes LeftDomains LeftBudget LeftTransfer LeftPhysical SignedPlan HollowTwo SignedRows SignedWeak CompletePair SignedLeft RightBoxes RightTakagi RightEdges RightArc FourthWick FourthGaussian FourthMarginals TwoPhaseBlock ThreeLargest FirstSixChecker FirstSixCert CasesCoverage SixForms Variance SixKernel SixSpikes FirstSix RowBounds)
fi
for name in "${modules[@]}"; do
  if [[ "$name" = BaseZ2 ]]; then
    echo 'Building BaseZ2'
    (cd "$out"; lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o BaseZ2.olean BaseZ2.lean)
    continue
  fi
  echo "Building $name"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/$name.olean" "$name.lean"
done
for name in "${modules[@]}"; do
  echo "Replaying $name"
  leanchecker --verbose "$name"
done
