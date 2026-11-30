/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots11
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection11valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (709+t.val) = true := by decide +kernel
theorem projection11valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (725+t.val) = true := by decide +kernel
theorem projection11valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (741+t.val) = true := by decide +kernel
theorem projection11valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (757+t.val) = true := by decide +kernel
theorem projection11valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (773+t.val) = true := by decide +kernel
theorem projection11valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (789+t.val) = true := by decide +kernel
theorem projection11valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (805+t.val) = true := by decide +kernel
theorem projection11valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap11 (821+t.val) = true := by decide +kernel
end Smale7.C07
