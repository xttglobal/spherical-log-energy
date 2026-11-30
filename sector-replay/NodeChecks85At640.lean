/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots85
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection85valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (709+t.val) = true := by decide +kernel
theorem projection85valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (725+t.val) = true := by decide +kernel
theorem projection85valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (741+t.val) = true := by decide +kernel
theorem projection85valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (757+t.val) = true := by decide +kernel
theorem projection85valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (773+t.val) = true := by decide +kernel
theorem projection85valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (789+t.val) = true := by decide +kernel
theorem projection85valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (805+t.val) = true := by decide +kernel
theorem projection85valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap85 (821+t.val) = true := by decide +kernel
end Smale7.C07
