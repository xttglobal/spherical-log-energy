/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots79
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection79valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (325+t.val) = true := by decide +kernel
theorem projection79valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (341+t.val) = true := by decide +kernel
theorem projection79valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (357+t.val) = true := by decide +kernel
theorem projection79valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (373+t.val) = true := by decide +kernel
theorem projection79valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (389+t.val) = true := by decide +kernel
theorem projection79valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (405+t.val) = true := by decide +kernel
theorem projection79valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (421+t.val) = true := by decide +kernel
theorem projection79valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap79 (437+t.val) = true := by decide +kernel
end Smale7.C07
