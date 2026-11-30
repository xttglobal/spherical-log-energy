/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots24
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection24valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (325+t.val) = true := by decide +kernel
theorem projection24valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (341+t.val) = true := by decide +kernel
theorem projection24valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (357+t.val) = true := by decide +kernel
theorem projection24valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (373+t.val) = true := by decide +kernel
theorem projection24valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (389+t.val) = true := by decide +kernel
theorem projection24valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (405+t.val) = true := by decide +kernel
theorem projection24valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (421+t.val) = true := by decide +kernel
theorem projection24valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (437+t.val) = true := by decide +kernel
end Smale7.C07
