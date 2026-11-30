/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection64
import NodeProjection65
import NodeProjection66
import NodeProjection67
import NodeProjection68
import NodeProjection69
import NodeProjection70
import NodeProjection71
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output64 : nodeMap64 1257 = nodeRegister 64 := by decide +kernel
theorem physicalNode64 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 64) =
      Gauss.weight (64:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 64) :=
  projected_physical h x (64:Fin 96) nodeMap64 nodeInputs64 output64 nodeProjection64
private theorem output65 : nodeMap65 1257 = nodeRegister 65 := by decide +kernel
theorem physicalNode65 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 65) =
      Gauss.weight (65:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 65) :=
  projected_physical h x (65:Fin 96) nodeMap65 nodeInputs65 output65 nodeProjection65
private theorem output66 : nodeMap66 1257 = nodeRegister 66 := by decide +kernel
theorem physicalNode66 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 66) =
      Gauss.weight (66:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 66) :=
  projected_physical h x (66:Fin 96) nodeMap66 nodeInputs66 output66 nodeProjection66
private theorem output67 : nodeMap67 1257 = nodeRegister 67 := by decide +kernel
theorem physicalNode67 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 67) =
      Gauss.weight (67:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 67) :=
  projected_physical h x (67:Fin 96) nodeMap67 nodeInputs67 output67 nodeProjection67
private theorem output68 : nodeMap68 1257 = nodeRegister 68 := by decide +kernel
theorem physicalNode68 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 68) =
      Gauss.weight (68:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 68) :=
  projected_physical h x (68:Fin 96) nodeMap68 nodeInputs68 output68 nodeProjection68
private theorem output69 : nodeMap69 1257 = nodeRegister 69 := by decide +kernel
theorem physicalNode69 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 69) =
      Gauss.weight (69:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 69) :=
  projected_physical h x (69:Fin 96) nodeMap69 nodeInputs69 output69 nodeProjection69
private theorem output70 : nodeMap70 1257 = nodeRegister 70 := by decide +kernel
theorem physicalNode70 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 70) =
      Gauss.weight (70:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 70) :=
  projected_physical h x (70:Fin 96) nodeMap70 nodeInputs70 output70 nodeProjection70
private theorem output71 : nodeMap71 1257 = nodeRegister 71 := by decide +kernel
theorem physicalNode71 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 71) =
      Gauss.weight (71:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 71) :=
  projected_physical h x (71:Fin 96) nodeMap71 nodeInputs71 output71 nodeProjection71
end Smale7.C07
