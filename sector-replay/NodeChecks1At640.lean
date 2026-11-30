/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots1
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection1valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (709+t.val) = true := by decide +kernel
theorem projection1valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (725+t.val) = true := by decide +kernel
theorem projection1valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (741+t.val) = true := by decide +kernel
theorem projection1valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (757+t.val) = true := by decide +kernel
theorem projection1valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (773+t.val) = true := by decide +kernel
theorem projection1valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (789+t.val) = true := by decide +kernel
theorem projection1valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (805+t.val) = true := by decide +kernel
theorem projection1valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap1 (821+t.val) = true := by decide +kernel
end Smale7.C07
