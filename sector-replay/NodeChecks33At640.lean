/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots33
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection33valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (709+t.val) = true := by decide +kernel
theorem projection33valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (725+t.val) = true := by decide +kernel
theorem projection33valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (741+t.val) = true := by decide +kernel
theorem projection33valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (757+t.val) = true := by decide +kernel
theorem projection33valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (773+t.val) = true := by decide +kernel
theorem projection33valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (789+t.val) = true := by decide +kernel
theorem projection33valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (805+t.val) = true := by decide +kernel
theorem projection33valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (821+t.val) = true := by decide +kernel
end Smale7.C07
