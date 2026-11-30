/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots9
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection9valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (709+t.val) = true := by decide +kernel
theorem projection9valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (725+t.val) = true := by decide +kernel
theorem projection9valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (741+t.val) = true := by decide +kernel
theorem projection9valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (757+t.val) = true := by decide +kernel
theorem projection9valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (773+t.val) = true := by decide +kernel
theorem projection9valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (789+t.val) = true := by decide +kernel
theorem projection9valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (805+t.val) = true := by decide +kernel
theorem projection9valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap9 (821+t.val) = true := by decide +kernel
end Smale7.C07
