/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots71
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection71valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (709+t.val) = true := by decide +kernel
theorem projection71valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (725+t.val) = true := by decide +kernel
theorem projection71valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (741+t.val) = true := by decide +kernel
theorem projection71valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (757+t.val) = true := by decide +kernel
theorem projection71valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (773+t.val) = true := by decide +kernel
theorem projection71valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (789+t.val) = true := by decide +kernel
theorem projection71valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (805+t.val) = true := by decide +kernel
theorem projection71valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap71 (821+t.val) = true := by decide +kernel
end Smale7.C07
