/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots19
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection19valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (325+t.val) = true := by decide +kernel
theorem projection19valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (341+t.val) = true := by decide +kernel
theorem projection19valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (357+t.val) = true := by decide +kernel
theorem projection19valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (373+t.val) = true := by decide +kernel
theorem projection19valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (389+t.val) = true := by decide +kernel
theorem projection19valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (405+t.val) = true := by decide +kernel
theorem projection19valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (421+t.val) = true := by decide +kernel
theorem projection19valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (437+t.val) = true := by decide +kernel
end Smale7.C07
