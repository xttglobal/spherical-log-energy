/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Hulla8a9abe8f08f495e4ccbPhysicalInputs
import LocalMidpointJointChecked
import Hulla8a9abe8f08f495e4ccbJointChecked
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine SectorJet

set_option maxHeartbeats 0
set_option maxRecDepth 32768

open SphericalLogEnergy.Sector
namespace SectorJet.SharedHessian
attribute [local irreducible] sampleJet
theorem hessianOK (k : Fin 6) : LocalOutputs.Exact true hessianPairs[k.val]! (LocalOutputs.hessian k) := by
  fin_cases k
  · exact SectorJet.LocalMidpointJoint.D00.jet
  · exact SectorJet.LocalMidpointJoint.D11.jet
  · exact SectorJet.LocalMidpointJoint.D22.jet
  · exact SectorJet.LocalMidpointJoint.D01.jet
  · exact SectorJet.LocalMidpointJoint.D02.jet
  · exact SectorJet.LocalMidpointJoint.D12.jet
theorem thirdOK (k : Fin 10) : sampleJet canonicalPrograms (leafInput SectorJet.Hulla8a9abe8f08f495e4ccb.leaf false)
    thirdTriples[k.val]! = .ok (SectorJet.Hulla8a9abe8f08f495e4ccb.third k) := by
  fin_cases k
  · exact SectorJet.Hulla8a9abe8f08f495e4ccbJoint.D000.jet
  · exact SectorJet.Hulla8a9abe8f08f495e4ccbJoint.D001.jet
  · exact SectorJet.Hulla8a9abe8f08f495e4ccbJoint.D002.jet
  · exact SectorJet.Hulla8a9abe8f08f495e4ccbJoint.D011.jet
  · exact SectorJet.Hulla8a9abe8f08f495e4ccbJoint.D012.jet
  · exact SectorJet.Hulla8a9abe8f08f495e4ccbJoint.D022.jet
  · exact SectorJet.Hulla8a9abe8f08f495e4ccbJoint.D111.jet
  · exact SectorJet.Hulla8a9abe8f08f495e4ccbJoint.D112.jet
  · exact SectorJet.Hulla8a9abe8f08f495e4ccbJoint.D122.jet
  · exact SectorJet.Hulla8a9abe8f08f495e4ccbJoint.D222.jet
theorem physical (x : Parameters3) (hx : LeafContains SectorJet.Hulla8a9abe8f08f495e4ccb.leaf x) :
    (finiteHessian x).Enclosed SectorJet.Hulla8a9abe8f08f495e4ccb.intervals ∧ LocalFiniteBounds (finiteHessian x) :=
  SharedInputs.physical hessianOK thirdOK x hx
theorem matrix (x : Parameters3) (hx : LeafContains SectorJet.Hulla8a9abe8f08f495e4ccb.leaf x) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ finiteValue) x (basis3 j) (basis3 i) ∈ matrix3 SectorJet.Hulla8a9abe8f08f495e4ccb.intervals i j :=
  SharedInputs.matrix hessianOK thirdOK x hx i j
theorem four_local_leaves (x : Parameters3) (hx : localBox.Contains (x 0) (x 1) (x 2)) :
    (finiteHessian x).Enclosed SectorJet.Hulla8a9abe8f08f495e4ccb.intervals ∧ LocalFiniteBounds (finiteHessian x) :=
  SharedInputs.localBounds hessianOK thirdOK x hx
end SectorJet.SharedHessian
