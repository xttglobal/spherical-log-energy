/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots37
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection37valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (325+t.val) = true := by decide +kernel
theorem projection37valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (341+t.val) = true := by decide +kernel
theorem projection37valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (357+t.val) = true := by decide +kernel
theorem projection37valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (373+t.val) = true := by decide +kernel
theorem projection37valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (389+t.val) = true := by decide +kernel
theorem projection37valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (405+t.val) = true := by decide +kernel
theorem projection37valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (421+t.val) = true := by decide +kernel
theorem projection37valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap37 (437+t.val) = true := by decide +kernel
end Smale7.C07
