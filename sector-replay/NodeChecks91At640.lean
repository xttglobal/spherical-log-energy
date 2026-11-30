/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots91
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection91valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (709+t.val) = true := by decide +kernel
theorem projection91valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (725+t.val) = true := by decide +kernel
theorem projection91valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (741+t.val) = true := by decide +kernel
theorem projection91valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (757+t.val) = true := by decide +kernel
theorem projection91valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (773+t.val) = true := by decide +kernel
theorem projection91valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (789+t.val) = true := by decide +kernel
theorem projection91valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (805+t.val) = true := by decide +kernel
theorem projection91valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap91 (821+t.val) = true := by decide +kernel
end Smale7.C07
