/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection8
import NodeProjection9
import NodeProjection10
import NodeProjection11
import NodeProjection12
import NodeProjection13
import NodeProjection14
import NodeProjection15
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output8 : nodeMap8 1257 = nodeRegister 8 := by decide +kernel
theorem physicalNode8 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 8) =
      Gauss.weight (8:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 8) :=
  projected_physical h x (8:Fin 96) nodeMap8 nodeInputs8 output8 nodeProjection8
private theorem output9 : nodeMap9 1257 = nodeRegister 9 := by decide +kernel
theorem physicalNode9 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 9) =
      Gauss.weight (9:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 9) :=
  projected_physical h x (9:Fin 96) nodeMap9 nodeInputs9 output9 nodeProjection9
private theorem output10 : nodeMap10 1257 = nodeRegister 10 := by decide +kernel
theorem physicalNode10 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 10) =
      Gauss.weight (10:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 10) :=
  projected_physical h x (10:Fin 96) nodeMap10 nodeInputs10 output10 nodeProjection10
private theorem output11 : nodeMap11 1257 = nodeRegister 11 := by decide +kernel
theorem physicalNode11 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 11) =
      Gauss.weight (11:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 11) :=
  projected_physical h x (11:Fin 96) nodeMap11 nodeInputs11 output11 nodeProjection11
private theorem output12 : nodeMap12 1257 = nodeRegister 12 := by decide +kernel
theorem physicalNode12 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 12) =
      Gauss.weight (12:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 12) :=
  projected_physical h x (12:Fin 96) nodeMap12 nodeInputs12 output12 nodeProjection12
private theorem output13 : nodeMap13 1257 = nodeRegister 13 := by decide +kernel
theorem physicalNode13 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 13) =
      Gauss.weight (13:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 13) :=
  projected_physical h x (13:Fin 96) nodeMap13 nodeInputs13 output13 nodeProjection13
private theorem output14 : nodeMap14 1257 = nodeRegister 14 := by decide +kernel
theorem physicalNode14 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 14) =
      Gauss.weight (14:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 14) :=
  projected_physical h x (14:Fin 96) nodeMap14 nodeInputs14 output14 nodeProjection14
private theorem output15 : nodeMap15 1257 = nodeRegister 15 := by decide +kernel
theorem physicalNode15 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 15) =
      Gauss.weight (15:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 15) :=
  projected_physical h x (15:Fin 96) nodeMap15 nodeInputs15 output15 nodeProjection15
end Smale7.C07
