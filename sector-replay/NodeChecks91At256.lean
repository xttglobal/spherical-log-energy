/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots91
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection91valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (325+t.val) = true := by decide +kernel
theorem projection91valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (341+t.val) = true := by decide +kernel
theorem projection91valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (357+t.val) = true := by decide +kernel
theorem projection91valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (373+t.val) = true := by decide +kernel
theorem projection91valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (389+t.val) = true := by decide +kernel
theorem projection91valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (405+t.val) = true := by decide +kernel
theorem projection91valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (421+t.val) = true := by decide +kernel
theorem projection91valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (437+t.val) = true := by decide +kernel
end Smale7.C07
