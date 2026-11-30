/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots83
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection83valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (325+t.val) = true := by decide +kernel
theorem projection83valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (341+t.val) = true := by decide +kernel
theorem projection83valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (357+t.val) = true := by decide +kernel
theorem projection83valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (373+t.val) = true := by decide +kernel
theorem projection83valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (389+t.val) = true := by decide +kernel
theorem projection83valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (405+t.val) = true := by decide +kernel
theorem projection83valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (421+t.val) = true := by decide +kernel
theorem projection83valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap83 (437+t.val) = true := by decide +kernel
end Smale7.C07
