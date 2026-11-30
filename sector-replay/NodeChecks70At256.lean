/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots70
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection70valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (325+t.val) = true := by decide +kernel
theorem projection70valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (341+t.val) = true := by decide +kernel
theorem projection70valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (357+t.val) = true := by decide +kernel
theorem projection70valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (373+t.val) = true := by decide +kernel
theorem projection70valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (389+t.val) = true := by decide +kernel
theorem projection70valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (405+t.val) = true := by decide +kernel
theorem projection70valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (421+t.val) = true := by decide +kernel
theorem projection70valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap70 (437+t.val) = true := by decide +kernel
end Smale7.C07
