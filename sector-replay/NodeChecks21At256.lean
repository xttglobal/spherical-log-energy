/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots21
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection21valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (325+t.val) = true := by decide +kernel
theorem projection21valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (341+t.val) = true := by decide +kernel
theorem projection21valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (357+t.val) = true := by decide +kernel
theorem projection21valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (373+t.val) = true := by decide +kernel
theorem projection21valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (389+t.val) = true := by decide +kernel
theorem projection21valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (405+t.val) = true := by decide +kernel
theorem projection21valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (421+t.val) = true := by decide +kernel
theorem projection21valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (437+t.val) = true := by decide +kernel
end Smale7.C07
