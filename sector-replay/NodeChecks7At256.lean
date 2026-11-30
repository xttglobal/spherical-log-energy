/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots7
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection7valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (325+t.val) = true := by decide +kernel
theorem projection7valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (341+t.val) = true := by decide +kernel
theorem projection7valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (357+t.val) = true := by decide +kernel
theorem projection7valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (373+t.val) = true := by decide +kernel
theorem projection7valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (389+t.val) = true := by decide +kernel
theorem projection7valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (405+t.val) = true := by decide +kernel
theorem projection7valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (421+t.val) = true := by decide +kernel
theorem projection7valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap7 (437+t.val) = true := by decide +kernel
end Smale7.C07
