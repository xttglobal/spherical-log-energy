/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots86
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection86valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (325+t.val) = true := by decide +kernel
theorem projection86valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (341+t.val) = true := by decide +kernel
theorem projection86valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (357+t.val) = true := by decide +kernel
theorem projection86valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (373+t.val) = true := by decide +kernel
theorem projection86valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (389+t.val) = true := by decide +kernel
theorem projection86valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (405+t.val) = true := by decide +kernel
theorem projection86valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (421+t.val) = true := by decide +kernel
theorem projection86valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (437+t.val) = true := by decide +kernel
end Smale7.C07
