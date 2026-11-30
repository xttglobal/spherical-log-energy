/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots29
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection29valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (325+t.val) = true := by decide +kernel
theorem projection29valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (341+t.val) = true := by decide +kernel
theorem projection29valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (357+t.val) = true := by decide +kernel
theorem projection29valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (373+t.val) = true := by decide +kernel
theorem projection29valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (389+t.val) = true := by decide +kernel
theorem projection29valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (405+t.val) = true := by decide +kernel
theorem projection29valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (421+t.val) = true := by decide +kernel
theorem projection29valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap29 (437+t.val) = true := by decide +kernel
end Smale7.C07
