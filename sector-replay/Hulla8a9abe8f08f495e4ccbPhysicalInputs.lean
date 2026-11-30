/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Hulla8a9abe8f08f495e4ccbHessian
import InputBridgeChecked
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine SectorJet

set_option maxHeartbeats 0
set_option maxRecDepth 32768

open SphericalLogEnergy.Sector
namespace SectorJet.SharedInputs
abbrev MidpointJets := ∀ k : Fin 6, LocalOutputs.Exact true hessianPairs[k.val]! (LocalOutputs.hessian k)
abbrev CubicJets := ∀ k : Fin 10, sampleJet canonicalPrograms (leafInput SectorJet.Hulla8a9abe8f08f495e4ccb.leaf false)
    thirdTriples[k.val]! = .ok (SectorJet.Hulla8a9abe8f08f495e4ccb.third k)
theorem physical (hH : MidpointJets) (ht : CubicJets) (x : Parameters3) (hx : LeafContains SectorJet.Hulla8a9abe8f08f495e4ccb.leaf x) :
    (finiteHessian x).Enclosed SectorJet.Hulla8a9abe8f08f495e4ccb.intervals ∧ LocalFiniteBounds (finiteHessian x) :=
  SectorJet.Hulla8a9abe8f08f495e4ccb.physical (archivedInputMembership physicalCalibrationEnclosures) hH ht x hx
theorem matrix (hH : MidpointJets) (ht : CubicJets) (x : Parameters3) (hx : LeafContains SectorJet.Hulla8a9abe8f08f495e4ccb.leaf x) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ finiteValue) x (basis3 j) (basis3 i) ∈ matrix3 SectorJet.Hulla8a9abe8f08f495e4ccb.intervals i j := by
  have hd := (sampled_third SectorJet.Hulla8a9abe8f08f495e4ccb.leaf _ (archivedInputMembership physicalCalibrationEnclosures)
    x hx 0 (SectorJet.Hulla8a9abe8f08f495e4ccb.third 0) (ht 0)).1
  exact matrix_encloses_fderiv x hd _ (physical hH ht x hx).1 i j
theorem localBounds (hH : MidpointJets) (ht : CubicJets) (x : Parameters3)
    (hx : localBox.Contains (x 0) (x 1) (x 2)) :
    (finiteHessian x).Enclosed SectorJet.Hulla8a9abe8f08f495e4ccb.intervals ∧ LocalFiniteBounds (finiteHessian x) :=
  physical hH ht x (containsLeaf_sound SectorJet.Hulla8a9abe8f08f495e4ccb.local_covered (localLeaf_contains x hx))
end SectorJet.SharedInputs
