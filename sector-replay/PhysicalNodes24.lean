/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection24
import NodeProjection25
import NodeProjection26
import NodeProjection27
import NodeProjection28
import NodeProjection29
import NodeProjection30
import NodeProjection31
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output24 : nodeMap24 1257 = nodeRegister 24 := by decide +kernel
theorem physicalNode24 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 24) =
      Gauss.weight (24:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 24) :=
  projected_physical h x (24:Fin 96) nodeMap24 nodeInputs24 output24 nodeProjection24
private theorem output25 : nodeMap25 1257 = nodeRegister 25 := by decide +kernel
theorem physicalNode25 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 25) =
      Gauss.weight (25:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 25) :=
  projected_physical h x (25:Fin 96) nodeMap25 nodeInputs25 output25 nodeProjection25
private theorem output26 : nodeMap26 1257 = nodeRegister 26 := by decide +kernel
theorem physicalNode26 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 26) =
      Gauss.weight (26:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 26) :=
  projected_physical h x (26:Fin 96) nodeMap26 nodeInputs26 output26 nodeProjection26
private theorem output27 : nodeMap27 1257 = nodeRegister 27 := by decide +kernel
theorem physicalNode27 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 27) =
      Gauss.weight (27:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 27) :=
  projected_physical h x (27:Fin 96) nodeMap27 nodeInputs27 output27 nodeProjection27
private theorem output28 : nodeMap28 1257 = nodeRegister 28 := by decide +kernel
theorem physicalNode28 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 28) =
      Gauss.weight (28:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 28) :=
  projected_physical h x (28:Fin 96) nodeMap28 nodeInputs28 output28 nodeProjection28
private theorem output29 : nodeMap29 1257 = nodeRegister 29 := by decide +kernel
theorem physicalNode29 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 29) =
      Gauss.weight (29:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 29) :=
  projected_physical h x (29:Fin 96) nodeMap29 nodeInputs29 output29 nodeProjection29
private theorem output30 : nodeMap30 1257 = nodeRegister 30 := by decide +kernel
theorem physicalNode30 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 30) =
      Gauss.weight (30:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 30) :=
  projected_physical h x (30:Fin 96) nodeMap30 nodeInputs30 output30 nodeProjection30
private theorem output31 : nodeMap31 1257 = nodeRegister 31 := by decide +kernel
theorem physicalNode31 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 31) =
      Gauss.weight (31:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 31) :=
  projected_physical h x (31:Fin 96) nodeMap31 nodeInputs31 output31 nodeProjection31
end Smale7.C07
