/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection80
import NodeProjection81
import NodeProjection82
import NodeProjection83
import NodeProjection84
import NodeProjection85
import NodeProjection86
import NodeProjection87
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output80 : nodeMap80 1257 = nodeRegister 80 := by decide +kernel
theorem physicalNode80 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 80) =
      Gauss.weight (80:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 80) :=
  projected_physical h x (80:Fin 96) nodeMap80 nodeInputs80 output80 nodeProjection80
private theorem output81 : nodeMap81 1257 = nodeRegister 81 := by decide +kernel
theorem physicalNode81 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 81) =
      Gauss.weight (81:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 81) :=
  projected_physical h x (81:Fin 96) nodeMap81 nodeInputs81 output81 nodeProjection81
private theorem output82 : nodeMap82 1257 = nodeRegister 82 := by decide +kernel
theorem physicalNode82 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 82) =
      Gauss.weight (82:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 82) :=
  projected_physical h x (82:Fin 96) nodeMap82 nodeInputs82 output82 nodeProjection82
private theorem output83 : nodeMap83 1257 = nodeRegister 83 := by decide +kernel
theorem physicalNode83 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 83) =
      Gauss.weight (83:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 83) :=
  projected_physical h x (83:Fin 96) nodeMap83 nodeInputs83 output83 nodeProjection83
private theorem output84 : nodeMap84 1257 = nodeRegister 84 := by decide +kernel
theorem physicalNode84 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 84) =
      Gauss.weight (84:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 84) :=
  projected_physical h x (84:Fin 96) nodeMap84 nodeInputs84 output84 nodeProjection84
private theorem output85 : nodeMap85 1257 = nodeRegister 85 := by decide +kernel
theorem physicalNode85 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 85) =
      Gauss.weight (85:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 85) :=
  projected_physical h x (85:Fin 96) nodeMap85 nodeInputs85 output85 nodeProjection85
private theorem output86 : nodeMap86 1257 = nodeRegister 86 := by decide +kernel
theorem physicalNode86 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 86) =
      Gauss.weight (86:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 86) :=
  projected_physical h x (86:Fin 96) nodeMap86 nodeInputs86 output86 nodeProjection86
private theorem output87 : nodeMap87 1257 = nodeRegister 87 := by decide +kernel
theorem physicalNode87 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 87) =
      Gauss.weight (87:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 87) :=
  projected_physical h x (87:Fin 96) nodeMap87 nodeInputs87 output87 nodeProjection87
end Smale7.C07
