/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots31
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection31valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (325+t.val) = true := by decide +kernel
theorem projection31valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (341+t.val) = true := by decide +kernel
theorem projection31valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (357+t.val) = true := by decide +kernel
theorem projection31valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (373+t.val) = true := by decide +kernel
theorem projection31valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (389+t.val) = true := by decide +kernel
theorem projection31valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (405+t.val) = true := by decide +kernel
theorem projection31valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (421+t.val) = true := by decide +kernel
theorem projection31valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (437+t.val) = true := by decide +kernel
end Smale7.C07
