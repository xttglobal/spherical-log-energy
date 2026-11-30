/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots41
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection41valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (325+t.val) = true := by decide +kernel
theorem projection41valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (341+t.val) = true := by decide +kernel
theorem projection41valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (357+t.val) = true := by decide +kernel
theorem projection41valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (373+t.val) = true := by decide +kernel
theorem projection41valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (389+t.val) = true := by decide +kernel
theorem projection41valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (405+t.val) = true := by decide +kernel
theorem projection41valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (421+t.val) = true := by decide +kernel
theorem projection41valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap41 (437+t.val) = true := by decide +kernel
end Smale7.C07
