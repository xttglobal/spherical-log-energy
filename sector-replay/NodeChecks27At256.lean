/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots27
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection27valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (325+t.val) = true := by decide +kernel
theorem projection27valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (341+t.val) = true := by decide +kernel
theorem projection27valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (357+t.val) = true := by decide +kernel
theorem projection27valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (373+t.val) = true := by decide +kernel
theorem projection27valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (389+t.val) = true := by decide +kernel
theorem projection27valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (405+t.val) = true := by decide +kernel
theorem projection27valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (421+t.val) = true := by decide +kernel
theorem projection27valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap27 (437+t.val) = true := by decide +kernel
end Smale7.C07
