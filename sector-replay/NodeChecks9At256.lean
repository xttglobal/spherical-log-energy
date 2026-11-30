/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots9
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection9valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (325+t.val) = true := by decide +kernel
theorem projection9valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (341+t.val) = true := by decide +kernel
theorem projection9valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (357+t.val) = true := by decide +kernel
theorem projection9valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (373+t.val) = true := by decide +kernel
theorem projection9valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (389+t.val) = true := by decide +kernel
theorem projection9valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (405+t.val) = true := by decide +kernel
theorem projection9valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (421+t.val) = true := by decide +kernel
theorem projection9valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (437+t.val) = true := by decide +kernel
end Smale7.C07
