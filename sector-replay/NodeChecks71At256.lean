/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots71
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection71valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (325+t.val) = true := by decide +kernel
theorem projection71valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (341+t.val) = true := by decide +kernel
theorem projection71valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (357+t.val) = true := by decide +kernel
theorem projection71valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (373+t.val) = true := by decide +kernel
theorem projection71valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (389+t.val) = true := by decide +kernel
theorem projection71valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (405+t.val) = true := by decide +kernel
theorem projection71valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (421+t.val) = true := by decide +kernel
theorem projection71valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (437+t.val) = true := by decide +kernel
end Smale7.C07
