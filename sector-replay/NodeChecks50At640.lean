/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots50
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection50valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (709+t.val) = true := by decide +kernel
theorem projection50valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (725+t.val) = true := by decide +kernel
theorem projection50valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (741+t.val) = true := by decide +kernel
theorem projection50valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (757+t.val) = true := by decide +kernel
theorem projection50valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (773+t.val) = true := by decide +kernel
theorem projection50valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (789+t.val) = true := by decide +kernel
theorem projection50valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (805+t.val) = true := by decide +kernel
theorem projection50valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap50 (821+t.val) = true := by decide +kernel
end Smale7.C07
