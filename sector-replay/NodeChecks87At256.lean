/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots87
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection87valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (325+t.val) = true := by decide +kernel
theorem projection87valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (341+t.val) = true := by decide +kernel
theorem projection87valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (357+t.val) = true := by decide +kernel
theorem projection87valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (373+t.val) = true := by decide +kernel
theorem projection87valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (389+t.val) = true := by decide +kernel
theorem projection87valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (405+t.val) = true := by decide +kernel
theorem projection87valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (421+t.val) = true := by decide +kernel
theorem projection87valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap87 (437+t.val) = true := by decide +kernel
end Smale7.C07
