/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots31
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection31valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (709+t.val) = true := by decide +kernel
theorem projection31valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (725+t.val) = true := by decide +kernel
theorem projection31valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (741+t.val) = true := by decide +kernel
theorem projection31valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (757+t.val) = true := by decide +kernel
theorem projection31valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (773+t.val) = true := by decide +kernel
theorem projection31valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (789+t.val) = true := by decide +kernel
theorem projection31valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (805+t.val) = true := by decide +kernel
theorem projection31valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap31 (821+t.val) = true := by decide +kernel
end Smale7.C07
