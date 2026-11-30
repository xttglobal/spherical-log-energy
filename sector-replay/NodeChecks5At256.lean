/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots5
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection5valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (325+t.val) = true := by decide +kernel
theorem projection5valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (341+t.val) = true := by decide +kernel
theorem projection5valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (357+t.val) = true := by decide +kernel
theorem projection5valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (373+t.val) = true := by decide +kernel
theorem projection5valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (389+t.val) = true := by decide +kernel
theorem projection5valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (405+t.val) = true := by decide +kernel
theorem projection5valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (421+t.val) = true := by decide +kernel
theorem projection5valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (437+t.val) = true := by decide +kernel
end Smale7.C07
