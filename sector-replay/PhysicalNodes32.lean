/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection32
import NodeProjection33
import NodeProjection34
import NodeProjection35
import NodeProjection36
import NodeProjection37
import NodeProjection38
import NodeProjection39
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output32 : nodeMap32 1257 = nodeRegister 32 := by decide +kernel
theorem physicalNode32 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 32) =
      Gauss.weight (32:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 32) :=
  projected_physical h x (32:Fin 96) nodeMap32 nodeInputs32 output32 nodeProjection32
private theorem output33 : nodeMap33 1257 = nodeRegister 33 := by decide +kernel
theorem physicalNode33 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 33) =
      Gauss.weight (33:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 33) :=
  projected_physical h x (33:Fin 96) nodeMap33 nodeInputs33 output33 nodeProjection33
private theorem output34 : nodeMap34 1257 = nodeRegister 34 := by decide +kernel
theorem physicalNode34 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 34) =
      Gauss.weight (34:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 34) :=
  projected_physical h x (34:Fin 96) nodeMap34 nodeInputs34 output34 nodeProjection34
private theorem output35 : nodeMap35 1257 = nodeRegister 35 := by decide +kernel
theorem physicalNode35 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 35) =
      Gauss.weight (35:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 35) :=
  projected_physical h x (35:Fin 96) nodeMap35 nodeInputs35 output35 nodeProjection35
private theorem output36 : nodeMap36 1257 = nodeRegister 36 := by decide +kernel
theorem physicalNode36 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 36) =
      Gauss.weight (36:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 36) :=
  projected_physical h x (36:Fin 96) nodeMap36 nodeInputs36 output36 nodeProjection36
private theorem output37 : nodeMap37 1257 = nodeRegister 37 := by decide +kernel
theorem physicalNode37 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 37) =
      Gauss.weight (37:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 37) :=
  projected_physical h x (37:Fin 96) nodeMap37 nodeInputs37 output37 nodeProjection37
private theorem output38 : nodeMap38 1257 = nodeRegister 38 := by decide +kernel
theorem physicalNode38 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 38) =
      Gauss.weight (38:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 38) :=
  projected_physical h x (38:Fin 96) nodeMap38 nodeInputs38 output38 nodeProjection38
private theorem output39 : nodeMap39 1257 = nodeRegister 39 := by decide +kernel
theorem physicalNode39 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 39) =
      Gauss.weight (39:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 39) :=
  projected_physical h x (39:Fin 96) nodeMap39 nodeInputs39 output39 nodeProjection39
end Smale7.C07
