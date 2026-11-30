/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots86
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection86valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (709+t.val) = true := by decide +kernel
theorem projection86valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (725+t.val) = true := by decide +kernel
theorem projection86valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (741+t.val) = true := by decide +kernel
theorem projection86valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (757+t.val) = true := by decide +kernel
theorem projection86valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (773+t.val) = true := by decide +kernel
theorem projection86valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (789+t.val) = true := by decide +kernel
theorem projection86valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (805+t.val) = true := by decide +kernel
theorem projection86valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap86 (821+t.val) = true := by decide +kernel
end Smale7.C07
