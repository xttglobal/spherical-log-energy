/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots42
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection42valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (325+t.val) = true := by decide +kernel
theorem projection42valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (341+t.val) = true := by decide +kernel
theorem projection42valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (357+t.val) = true := by decide +kernel
theorem projection42valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (373+t.val) = true := by decide +kernel
theorem projection42valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (389+t.val) = true := by decide +kernel
theorem projection42valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (405+t.val) = true := by decide +kernel
theorem projection42valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (421+t.val) = true := by decide +kernel
theorem projection42valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (437+t.val) = true := by decide +kernel
end Smale7.C07
