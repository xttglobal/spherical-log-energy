/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots48
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection48valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (325+t.val) = true := by decide +kernel
theorem projection48valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (341+t.val) = true := by decide +kernel
theorem projection48valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (357+t.val) = true := by decide +kernel
theorem projection48valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (373+t.val) = true := by decide +kernel
theorem projection48valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (389+t.val) = true := by decide +kernel
theorem projection48valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (405+t.val) = true := by decide +kernel
theorem projection48valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (421+t.val) = true := by decide +kernel
theorem projection48valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (437+t.val) = true := by decide +kernel
end Smale7.C07
