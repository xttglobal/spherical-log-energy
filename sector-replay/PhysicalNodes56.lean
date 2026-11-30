/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection56
import NodeProjection57
import NodeProjection58
import NodeProjection59
import NodeProjection60
import NodeProjection61
import NodeProjection62
import NodeProjection63
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output56 : nodeMap56 1257 = nodeRegister 56 := by decide +kernel
theorem physicalNode56 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 56) =
      Gauss.weight (56:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 56) :=
  projected_physical h x (56:Fin 96) nodeMap56 nodeInputs56 output56 nodeProjection56
private theorem output57 : nodeMap57 1257 = nodeRegister 57 := by decide +kernel
theorem physicalNode57 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 57) =
      Gauss.weight (57:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 57) :=
  projected_physical h x (57:Fin 96) nodeMap57 nodeInputs57 output57 nodeProjection57
private theorem output58 : nodeMap58 1257 = nodeRegister 58 := by decide +kernel
theorem physicalNode58 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 58) =
      Gauss.weight (58:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 58) :=
  projected_physical h x (58:Fin 96) nodeMap58 nodeInputs58 output58 nodeProjection58
private theorem output59 : nodeMap59 1257 = nodeRegister 59 := by decide +kernel
theorem physicalNode59 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 59) =
      Gauss.weight (59:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 59) :=
  projected_physical h x (59:Fin 96) nodeMap59 nodeInputs59 output59 nodeProjection59
private theorem output60 : nodeMap60 1257 = nodeRegister 60 := by decide +kernel
theorem physicalNode60 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 60) =
      Gauss.weight (60:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 60) :=
  projected_physical h x (60:Fin 96) nodeMap60 nodeInputs60 output60 nodeProjection60
private theorem output61 : nodeMap61 1257 = nodeRegister 61 := by decide +kernel
theorem physicalNode61 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 61) =
      Gauss.weight (61:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 61) :=
  projected_physical h x (61:Fin 96) nodeMap61 nodeInputs61 output61 nodeProjection61
private theorem output62 : nodeMap62 1257 = nodeRegister 62 := by decide +kernel
theorem physicalNode62 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 62) =
      Gauss.weight (62:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 62) :=
  projected_physical h x (62:Fin 96) nodeMap62 nodeInputs62 output62 nodeProjection62
private theorem output63 : nodeMap63 1257 = nodeRegister 63 := by decide +kernel
theorem physicalNode63 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 63) =
      Gauss.weight (63:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 63) :=
  projected_physical h x (63:Fin 96) nodeMap63 nodeInputs63 output63 nodeProjection63
end Smale7.C07
