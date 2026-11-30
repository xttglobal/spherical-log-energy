/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots84
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection84valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (325+t.val) = true := by decide +kernel
theorem projection84valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (341+t.val) = true := by decide +kernel
theorem projection84valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (357+t.val) = true := by decide +kernel
theorem projection84valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (373+t.val) = true := by decide +kernel
theorem projection84valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (389+t.val) = true := by decide +kernel
theorem projection84valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (405+t.val) = true := by decide +kernel
theorem projection84valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (421+t.val) = true := by decide +kernel
theorem projection84valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap84 (437+t.val) = true := by decide +kernel
end Smale7.C07
