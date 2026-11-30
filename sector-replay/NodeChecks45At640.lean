/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots45
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection45valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (709+t.val) = true := by decide +kernel
theorem projection45valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (725+t.val) = true := by decide +kernel
theorem projection45valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (741+t.val) = true := by decide +kernel
theorem projection45valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (757+t.val) = true := by decide +kernel
theorem projection45valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (773+t.val) = true := by decide +kernel
theorem projection45valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (789+t.val) = true := by decide +kernel
theorem projection45valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (805+t.val) = true := by decide +kernel
theorem projection45valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap45 (821+t.val) = true := by decide +kernel
end Smale7.C07
