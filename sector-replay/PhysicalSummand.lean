/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
namespace Smale7.C07
open Finset SphericalLogEnergy SphericalLogEnergy.Sector

def physicalSummand (i : Fin 96) : Prop := ∀ (h : CalibrationEnclosures) (x : Parameters3),
  runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister i) =
    Gauss.weight i*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node i)

theorem assembleRealSum (a b : Fin 96 → ℝ) (p w γ : ℝ) (ha : p = w*(∑ i,a i)-γ)
    (hab : ∀ i,a i=b i) : p = w*(∑ i,b i)-γ :=
  ha.trans (congrArg (fun y : ℝ => w*y-γ) (Finset.sum_congr rfl (fun i _ => hab i)))

theorem physical_width (h : CalibrationEnclosures) (x : Parameters3) :
    sectorEnv (archivedValue h) x 2 = x 2 := rfl

theorem archived_facet (h : CalibrationEnclosures) (x : Parameters3) :
    sectorEnv (archivedValue h) x 5 = facetCoefficient := rfl

end Smale7.C07
