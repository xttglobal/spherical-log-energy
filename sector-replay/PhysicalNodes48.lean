/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection48
import NodeProjection49
import NodeProjection50
import NodeProjection51
import NodeProjection52
import NodeProjection53
import NodeProjection54
import NodeProjection55
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output48 : nodeMap48 1257 = nodeRegister 48 := by decide +kernel
theorem physicalNode48 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 48) =
      Gauss.weight (48:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 48) :=
  projected_physical h x (48:Fin 96) nodeMap48 nodeInputs48 output48 nodeProjection48
private theorem output49 : nodeMap49 1257 = nodeRegister 49 := by decide +kernel
theorem physicalNode49 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 49) =
      Gauss.weight (49:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 49) :=
  projected_physical h x (49:Fin 96) nodeMap49 nodeInputs49 output49 nodeProjection49
private theorem output50 : nodeMap50 1257 = nodeRegister 50 := by decide +kernel
theorem physicalNode50 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 50) =
      Gauss.weight (50:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 50) :=
  projected_physical h x (50:Fin 96) nodeMap50 nodeInputs50 output50 nodeProjection50
private theorem output51 : nodeMap51 1257 = nodeRegister 51 := by decide +kernel
theorem physicalNode51 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 51) =
      Gauss.weight (51:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 51) :=
  projected_physical h x (51:Fin 96) nodeMap51 nodeInputs51 output51 nodeProjection51
private theorem output52 : nodeMap52 1257 = nodeRegister 52 := by decide +kernel
theorem physicalNode52 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 52) =
      Gauss.weight (52:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 52) :=
  projected_physical h x (52:Fin 96) nodeMap52 nodeInputs52 output52 nodeProjection52
private theorem output53 : nodeMap53 1257 = nodeRegister 53 := by decide +kernel
theorem physicalNode53 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 53) =
      Gauss.weight (53:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 53) :=
  projected_physical h x (53:Fin 96) nodeMap53 nodeInputs53 output53 nodeProjection53
private theorem output54 : nodeMap54 1257 = nodeRegister 54 := by decide +kernel
theorem physicalNode54 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 54) =
      Gauss.weight (54:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 54) :=
  projected_physical h x (54:Fin 96) nodeMap54 nodeInputs54 output54 nodeProjection54
private theorem output55 : nodeMap55 1257 = nodeRegister 55 := by decide +kernel
theorem physicalNode55 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 55) =
      Gauss.weight (55:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 55) :=
  projected_physical h x (55:Fin 96) nodeMap55 nodeInputs55 output55 nodeProjection55
end Smale7.C07
