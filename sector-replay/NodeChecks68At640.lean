/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots68
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection68valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (709+t.val) = true := by decide +kernel
theorem projection68valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (725+t.val) = true := by decide +kernel
theorem projection68valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (741+t.val) = true := by decide +kernel
theorem projection68valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (757+t.val) = true := by decide +kernel
theorem projection68valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (773+t.val) = true := by decide +kernel
theorem projection68valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (789+t.val) = true := by decide +kernel
theorem projection68valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (805+t.val) = true := by decide +kernel
theorem projection68valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap68 (821+t.val) = true := by decide +kernel
end Smale7.C07
