/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots22
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection22valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (325+t.val) = true := by decide +kernel
theorem projection22valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (341+t.val) = true := by decide +kernel
theorem projection22valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (357+t.val) = true := by decide +kernel
theorem projection22valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (373+t.val) = true := by decide +kernel
theorem projection22valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (389+t.val) = true := by decide +kernel
theorem projection22valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (405+t.val) = true := by decide +kernel
theorem projection22valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (421+t.val) = true := by decide +kernel
theorem projection22valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap22 (437+t.val) = true := by decide +kernel
end Smale7.C07
