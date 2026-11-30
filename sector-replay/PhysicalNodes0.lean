/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection0
import NodeProjection1
import NodeProjection2
import NodeProjection3
import NodeProjection4
import NodeProjection5
import NodeProjection6
import NodeProjection7
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output0 : nodeMap0 1257 = nodeRegister 0 := by decide +kernel
theorem physicalNode0 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 0) =
      Gauss.weight (0:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 0) :=
  projected_physical h x (0:Fin 96) nodeMap0 nodeInputs0 output0 nodeProjection0
private theorem output1 : nodeMap1 1257 = nodeRegister 1 := by decide +kernel
theorem physicalNode1 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 1) =
      Gauss.weight (1:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 1) :=
  projected_physical h x (1:Fin 96) nodeMap1 nodeInputs1 output1 nodeProjection1
private theorem output2 : nodeMap2 1257 = nodeRegister 2 := by decide +kernel
theorem physicalNode2 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 2) =
      Gauss.weight (2:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 2) :=
  projected_physical h x (2:Fin 96) nodeMap2 nodeInputs2 output2 nodeProjection2
private theorem output3 : nodeMap3 1257 = nodeRegister 3 := by decide +kernel
theorem physicalNode3 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 3) =
      Gauss.weight (3:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 3) :=
  projected_physical h x (3:Fin 96) nodeMap3 nodeInputs3 output3 nodeProjection3
private theorem output4 : nodeMap4 1257 = nodeRegister 4 := by decide +kernel
theorem physicalNode4 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 4) =
      Gauss.weight (4:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 4) :=
  projected_physical h x (4:Fin 96) nodeMap4 nodeInputs4 output4 nodeProjection4
private theorem output5 : nodeMap5 1257 = nodeRegister 5 := by decide +kernel
theorem physicalNode5 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 5) =
      Gauss.weight (5:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 5) :=
  projected_physical h x (5:Fin 96) nodeMap5 nodeInputs5 output5 nodeProjection5
private theorem output6 : nodeMap6 1257 = nodeRegister 6 := by decide +kernel
theorem physicalNode6 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 6) =
      Gauss.weight (6:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 6) :=
  projected_physical h x (6:Fin 96) nodeMap6 nodeInputs6 output6 nodeProjection6
private theorem output7 : nodeMap7 1257 = nodeRegister 7 := by decide +kernel
theorem physicalNode7 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 7) =
      Gauss.weight (7:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 7) :=
  projected_physical h x (7:Fin 96) nodeMap7 nodeInputs7 output7 nodeProjection7
end Smale7.C07
