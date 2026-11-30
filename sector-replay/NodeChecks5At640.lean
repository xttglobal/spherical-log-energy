/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots5
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection5valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (709+t.val) = true := by decide +kernel
theorem projection5valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (725+t.val) = true := by decide +kernel
theorem projection5valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (741+t.val) = true := by decide +kernel
theorem projection5valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (757+t.val) = true := by decide +kernel
theorem projection5valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (773+t.val) = true := by decide +kernel
theorem projection5valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (789+t.val) = true := by decide +kernel
theorem projection5valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (805+t.val) = true := by decide +kernel
theorem projection5valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap5 (821+t.val) = true := by decide +kernel
end Smale7.C07
