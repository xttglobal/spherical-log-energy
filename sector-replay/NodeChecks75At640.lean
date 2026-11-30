/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots75
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection75valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (709+t.val) = true := by decide +kernel
theorem projection75valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (725+t.val) = true := by decide +kernel
theorem projection75valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (741+t.val) = true := by decide +kernel
theorem projection75valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (757+t.val) = true := by decide +kernel
theorem projection75valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (773+t.val) = true := by decide +kernel
theorem projection75valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (789+t.val) = true := by decide +kernel
theorem projection75valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (805+t.val) = true := by decide +kernel
theorem projection75valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap75 (821+t.val) = true := by decide +kernel
end Smale7.C07
