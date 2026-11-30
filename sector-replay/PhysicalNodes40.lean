/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection40
import NodeProjection41
import NodeProjection42
import NodeProjection43
import NodeProjection44
import NodeProjection45
import NodeProjection46
import NodeProjection47
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output40 : nodeMap40 1257 = nodeRegister 40 := by decide +kernel
theorem physicalNode40 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 40) =
      Gauss.weight (40:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 40) :=
  projected_physical h x (40:Fin 96) nodeMap40 nodeInputs40 output40 nodeProjection40
private theorem output41 : nodeMap41 1257 = nodeRegister 41 := by decide +kernel
theorem physicalNode41 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 41) =
      Gauss.weight (41:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 41) :=
  projected_physical h x (41:Fin 96) nodeMap41 nodeInputs41 output41 nodeProjection41
private theorem output42 : nodeMap42 1257 = nodeRegister 42 := by decide +kernel
theorem physicalNode42 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 42) =
      Gauss.weight (42:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 42) :=
  projected_physical h x (42:Fin 96) nodeMap42 nodeInputs42 output42 nodeProjection42
private theorem output43 : nodeMap43 1257 = nodeRegister 43 := by decide +kernel
theorem physicalNode43 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 43) =
      Gauss.weight (43:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 43) :=
  projected_physical h x (43:Fin 96) nodeMap43 nodeInputs43 output43 nodeProjection43
private theorem output44 : nodeMap44 1257 = nodeRegister 44 := by decide +kernel
theorem physicalNode44 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 44) =
      Gauss.weight (44:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 44) :=
  projected_physical h x (44:Fin 96) nodeMap44 nodeInputs44 output44 nodeProjection44
private theorem output45 : nodeMap45 1257 = nodeRegister 45 := by decide +kernel
theorem physicalNode45 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 45) =
      Gauss.weight (45:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 45) :=
  projected_physical h x (45:Fin 96) nodeMap45 nodeInputs45 output45 nodeProjection45
private theorem output46 : nodeMap46 1257 = nodeRegister 46 := by decide +kernel
theorem physicalNode46 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 46) =
      Gauss.weight (46:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 46) :=
  projected_physical h x (46:Fin 96) nodeMap46 nodeInputs46 output46 nodeProjection46
private theorem output47 : nodeMap47 1257 = nodeRegister 47 := by decide +kernel
theorem physicalNode47 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 47) =
      Gauss.weight (47:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 47) :=
  projected_physical h x (47:Fin 96) nodeMap47 nodeInputs47 output47 nodeProjection47
end Smale7.C07
