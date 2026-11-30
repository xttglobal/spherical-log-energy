/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots51
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection51valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (325+t.val) = true := by decide +kernel
theorem projection51valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (341+t.val) = true := by decide +kernel
theorem projection51valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (357+t.val) = true := by decide +kernel
theorem projection51valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (373+t.val) = true := by decide +kernel
theorem projection51valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (389+t.val) = true := by decide +kernel
theorem projection51valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (405+t.val) = true := by decide +kernel
theorem projection51valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (421+t.val) = true := by decide +kernel
theorem projection51valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap51 (437+t.val) = true := by decide +kernel
end Smale7.C07
