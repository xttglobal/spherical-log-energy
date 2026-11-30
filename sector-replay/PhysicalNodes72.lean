/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection72
import NodeProjection73
import NodeProjection74
import NodeProjection75
import NodeProjection76
import NodeProjection77
import NodeProjection78
import NodeProjection79
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output72 : nodeMap72 1257 = nodeRegister 72 := by decide +kernel
theorem physicalNode72 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 72) =
      Gauss.weight (72:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 72) :=
  projected_physical h x (72:Fin 96) nodeMap72 nodeInputs72 output72 nodeProjection72
private theorem output73 : nodeMap73 1257 = nodeRegister 73 := by decide +kernel
theorem physicalNode73 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 73) =
      Gauss.weight (73:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 73) :=
  projected_physical h x (73:Fin 96) nodeMap73 nodeInputs73 output73 nodeProjection73
private theorem output74 : nodeMap74 1257 = nodeRegister 74 := by decide +kernel
theorem physicalNode74 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 74) =
      Gauss.weight (74:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 74) :=
  projected_physical h x (74:Fin 96) nodeMap74 nodeInputs74 output74 nodeProjection74
private theorem output75 : nodeMap75 1257 = nodeRegister 75 := by decide +kernel
theorem physicalNode75 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 75) =
      Gauss.weight (75:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 75) :=
  projected_physical h x (75:Fin 96) nodeMap75 nodeInputs75 output75 nodeProjection75
private theorem output76 : nodeMap76 1257 = nodeRegister 76 := by decide +kernel
theorem physicalNode76 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 76) =
      Gauss.weight (76:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 76) :=
  projected_physical h x (76:Fin 96) nodeMap76 nodeInputs76 output76 nodeProjection76
private theorem output77 : nodeMap77 1257 = nodeRegister 77 := by decide +kernel
theorem physicalNode77 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 77) =
      Gauss.weight (77:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 77) :=
  projected_physical h x (77:Fin 96) nodeMap77 nodeInputs77 output77 nodeProjection77
private theorem output78 : nodeMap78 1257 = nodeRegister 78 := by decide +kernel
theorem physicalNode78 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 78) =
      Gauss.weight (78:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 78) :=
  projected_physical h x (78:Fin 96) nodeMap78 nodeInputs78 output78 nodeProjection78
private theorem output79 : nodeMap79 1257 = nodeRegister 79 := by decide +kernel
theorem physicalNode79 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 79) =
      Gauss.weight (79:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 79) :=
  projected_physical h x (79:Fin 96) nodeMap79 nodeInputs79 output79 nodeProjection79
end Smale7.C07
