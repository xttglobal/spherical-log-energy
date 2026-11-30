/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots74
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection74valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (325+t.val) = true := by decide +kernel
theorem projection74valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (341+t.val) = true := by decide +kernel
theorem projection74valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (357+t.val) = true := by decide +kernel
theorem projection74valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (373+t.val) = true := by decide +kernel
theorem projection74valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (389+t.val) = true := by decide +kernel
theorem projection74valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (405+t.val) = true := by decide +kernel
theorem projection74valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (421+t.val) = true := by decide +kernel
theorem projection74valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap74 (437+t.val) = true := by decide +kernel
end Smale7.C07
