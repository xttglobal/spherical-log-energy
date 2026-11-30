/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots10
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection10valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (325+t.val) = true := by decide +kernel
theorem projection10valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (341+t.val) = true := by decide +kernel
theorem projection10valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (357+t.val) = true := by decide +kernel
theorem projection10valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (373+t.val) = true := by decide +kernel
theorem projection10valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (389+t.val) = true := by decide +kernel
theorem projection10valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (405+t.val) = true := by decide +kernel
theorem projection10valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (421+t.val) = true := by decide +kernel
theorem projection10valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (437+t.val) = true := by decide +kernel
end Smale7.C07
