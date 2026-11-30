/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AllPhysicalSummands
namespace Smale7.C07
open Finset SphericalLogEnergy SphericalLogEnergy.Sector

theorem sectorOutput_eq_finiteAction (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) sectorOutput =
      latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  let v := sectorEnv (archivedValue h) x
  let a (i : Fin 96) := runReal sectorProgram 2541 v (nodeRegister i)
  let b (i : Fin 96) := Gauss.weight i*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node i)
  have hw : v 2 = x 2 := physical_width h x
  have hg : v 5 = facetCoefficient := archived_facet h x
  have H : runReal sectorProgram 2541 v sectorOutput = v 2*(∑ i,b i)-v 5 :=
    assembleRealSum a b _ _ _ (sectorOutput_eq_sum v) (fun i => allPhysicalSummands i h x)
  exact H.trans (congrArg₂ (fun t c : ℝ => t*(∑ i,b i)-c) hw hg)
end Smale7.C07
