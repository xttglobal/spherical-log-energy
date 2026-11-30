/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection16
import NodeProjection17
import NodeProjection18
import NodeProjection19
import NodeProjection20
import NodeProjection21
import NodeProjection22
import NodeProjection23
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output16 : nodeMap16 1257 = nodeRegister 16 := by decide +kernel
theorem physicalNode16 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 16) =
      Gauss.weight (16:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 16) :=
  projected_physical h x (16:Fin 96) nodeMap16 nodeInputs16 output16 nodeProjection16
private theorem output17 : nodeMap17 1257 = nodeRegister 17 := by decide +kernel
theorem physicalNode17 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 17) =
      Gauss.weight (17:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 17) :=
  projected_physical h x (17:Fin 96) nodeMap17 nodeInputs17 output17 nodeProjection17
private theorem output18 : nodeMap18 1257 = nodeRegister 18 := by decide +kernel
theorem physicalNode18 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 18) =
      Gauss.weight (18:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 18) :=
  projected_physical h x (18:Fin 96) nodeMap18 nodeInputs18 output18 nodeProjection18
private theorem output19 : nodeMap19 1257 = nodeRegister 19 := by decide +kernel
theorem physicalNode19 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 19) =
      Gauss.weight (19:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 19) :=
  projected_physical h x (19:Fin 96) nodeMap19 nodeInputs19 output19 nodeProjection19
private theorem output20 : nodeMap20 1257 = nodeRegister 20 := by decide +kernel
theorem physicalNode20 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 20) =
      Gauss.weight (20:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 20) :=
  projected_physical h x (20:Fin 96) nodeMap20 nodeInputs20 output20 nodeProjection20
private theorem output21 : nodeMap21 1257 = nodeRegister 21 := by decide +kernel
theorem physicalNode21 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 21) =
      Gauss.weight (21:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 21) :=
  projected_physical h x (21:Fin 96) nodeMap21 nodeInputs21 output21 nodeProjection21
private theorem output22 : nodeMap22 1257 = nodeRegister 22 := by decide +kernel
theorem physicalNode22 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 22) =
      Gauss.weight (22:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 22) :=
  projected_physical h x (22:Fin 96) nodeMap22 nodeInputs22 output22 nodeProjection22
private theorem output23 : nodeMap23 1257 = nodeRegister 23 := by decide +kernel
theorem physicalNode23 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 23) =
      Gauss.weight (23:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 23) :=
  projected_physical h x (23:Fin 96) nodeMap23 nodeInputs23 output23 nodeProjection23
end Smale7.C07
