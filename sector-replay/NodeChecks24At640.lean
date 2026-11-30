/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots24
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection24valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (709+t.val) = true := by decide +kernel
theorem projection24valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (725+t.val) = true := by decide +kernel
theorem projection24valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (741+t.val) = true := by decide +kernel
theorem projection24valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (757+t.val) = true := by decide +kernel
theorem projection24valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (773+t.val) = true := by decide +kernel
theorem projection24valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (789+t.val) = true := by decide +kernel
theorem projection24valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (805+t.val) = true := by decide +kernel
theorem projection24valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (821+t.val) = true := by decide +kernel
end Smale7.C07
