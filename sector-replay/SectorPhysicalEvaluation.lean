/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalSectorProgram
import PressureCalibration
namespace Smale7.C07
open SphericalLogEnergy.Sector
theorem actual_finite_evaluation (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue physicalCalibrationEnclosures) x) sectorOutput =
      latticeModel.finiteAction (x 0) (x 1) (x 2) :=
  sectorOutput_eq_finiteAction physicalCalibrationEnclosures x
end Smale7.C07
