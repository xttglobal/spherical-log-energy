/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots48
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection48valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (709+t.val) = true := by decide +kernel
theorem projection48valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (725+t.val) = true := by decide +kernel
theorem projection48valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (741+t.val) = true := by decide +kernel
theorem projection48valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (757+t.val) = true := by decide +kernel
theorem projection48valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (773+t.val) = true := by decide +kernel
theorem projection48valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (789+t.val) = true := by decide +kernel
theorem projection48valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (805+t.val) = true := by decide +kernel
theorem projection48valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap48 (821+t.val) = true := by decide +kernel
end Smale7.C07
