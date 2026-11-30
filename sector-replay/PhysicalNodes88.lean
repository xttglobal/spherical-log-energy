/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProjection
import NodeProjection88
import NodeProjection89
import NodeProjection90
import NodeProjection91
import NodeProjection92
import NodeProjection93
import NodeProjection94
import NodeProjection95
namespace Smale7.C07
open SphericalLogEnergy SphericalLogEnergy.Sector
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
private theorem output88 : nodeMap88 1257 = nodeRegister 88 := by decide +kernel
theorem physicalNode88 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 88) =
      Gauss.weight (88:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 88) :=
  projected_physical h x (88:Fin 96) nodeMap88 nodeInputs88 output88 nodeProjection88
private theorem output89 : nodeMap89 1257 = nodeRegister 89 := by decide +kernel
theorem physicalNode89 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 89) =
      Gauss.weight (89:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 89) :=
  projected_physical h x (89:Fin 96) nodeMap89 nodeInputs89 output89 nodeProjection89
private theorem output90 : nodeMap90 1257 = nodeRegister 90 := by decide +kernel
theorem physicalNode90 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 90) =
      Gauss.weight (90:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 90) :=
  projected_physical h x (90:Fin 96) nodeMap90 nodeInputs90 output90 nodeProjection90
private theorem output91 : nodeMap91 1257 = nodeRegister 91 := by decide +kernel
theorem physicalNode91 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 91) =
      Gauss.weight (91:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 91) :=
  projected_physical h x (91:Fin 96) nodeMap91 nodeInputs91 output91 nodeProjection91
private theorem output92 : nodeMap92 1257 = nodeRegister 92 := by decide +kernel
theorem physicalNode92 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 92) =
      Gauss.weight (92:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 92) :=
  projected_physical h x (92:Fin 96) nodeMap92 nodeInputs92 output92 nodeProjection92
private theorem output93 : nodeMap93 1257 = nodeRegister 93 := by decide +kernel
theorem physicalNode93 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 93) =
      Gauss.weight (93:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 93) :=
  projected_physical h x (93:Fin 96) nodeMap93 nodeInputs93 output93 nodeProjection93
private theorem output94 : nodeMap94 1257 = nodeRegister 94 := by decide +kernel
theorem physicalNode94 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 94) =
      Gauss.weight (94:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 94) :=
  projected_physical h x (94:Fin 96) nodeMap94 nodeInputs94 output94 nodeProjection94
private theorem output95 : nodeMap95 1257 = nodeRegister 95 := by decide +kernel
theorem physicalNode95 (h : CalibrationEnclosures) (x : Parameters3) :
    runReal sectorProgram 2541 (sectorEnv (archivedValue h) x) (nodeRegister 95) =
      Gauss.weight (95:Fin 96)*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node 95) :=
  projected_physical h x (95:Fin 96) nodeMap95 nodeInputs95 output95 nodeProjection95
end Smale7.C07
