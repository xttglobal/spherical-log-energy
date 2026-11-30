/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots50
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection50valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (325+t.val) = true := by decide +kernel
theorem projection50valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (341+t.val) = true := by decide +kernel
theorem projection50valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (357+t.val) = true := by decide +kernel
theorem projection50valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (373+t.val) = true := by decide +kernel
theorem projection50valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (389+t.val) = true := by decide +kernel
theorem projection50valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (405+t.val) = true := by decide +kernel
theorem projection50valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (421+t.val) = true := by decide +kernel
theorem projection50valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (437+t.val) = true := by decide +kernel
end Smale7.C07
