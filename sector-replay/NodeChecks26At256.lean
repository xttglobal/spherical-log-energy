/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots26
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection26valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (325+t.val) = true := by decide +kernel
theorem projection26valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (341+t.val) = true := by decide +kernel
theorem projection26valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (357+t.val) = true := by decide +kernel
theorem projection26valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (373+t.val) = true := by decide +kernel
theorem projection26valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (389+t.val) = true := by decide +kernel
theorem projection26valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (405+t.val) = true := by decide +kernel
theorem projection26valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (421+t.val) = true := by decide +kernel
theorem projection26valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap26 (437+t.val) = true := by decide +kernel
end Smale7.C07
