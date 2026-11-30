/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots6
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection6valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (325+t.val) = true := by decide +kernel
theorem projection6valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (341+t.val) = true := by decide +kernel
theorem projection6valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (357+t.val) = true := by decide +kernel
theorem projection6valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (373+t.val) = true := by decide +kernel
theorem projection6valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (389+t.val) = true := by decide +kernel
theorem projection6valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (405+t.val) = true := by decide +kernel
theorem projection6valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (421+t.val) = true := by decide +kernel
theorem projection6valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap6 (437+t.val) = true := by decide +kernel
end Smale7.C07
