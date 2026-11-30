/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots20
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection20valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (325+t.val) = true := by decide +kernel
theorem projection20valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (341+t.val) = true := by decide +kernel
theorem projection20valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (357+t.val) = true := by decide +kernel
theorem projection20valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (373+t.val) = true := by decide +kernel
theorem projection20valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (389+t.val) = true := by decide +kernel
theorem projection20valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (405+t.val) = true := by decide +kernel
theorem projection20valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (421+t.val) = true := by decide +kernel
theorem projection20valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap20 (437+t.val) = true := by decide +kernel
end Smale7.C07
