/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots42
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection42valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (709+t.val) = true := by decide +kernel
theorem projection42valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (725+t.val) = true := by decide +kernel
theorem projection42valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (741+t.val) = true := by decide +kernel
theorem projection42valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (757+t.val) = true := by decide +kernel
theorem projection42valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (773+t.val) = true := by decide +kernel
theorem projection42valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (789+t.val) = true := by decide +kernel
theorem projection42valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (805+t.val) = true := by decide +kernel
theorem projection42valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap42 (821+t.val) = true := by decide +kernel
end Smale7.C07
