/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots15
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection15valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (709+t.val) = true := by decide +kernel
theorem projection15valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (725+t.val) = true := by decide +kernel
theorem projection15valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (741+t.val) = true := by decide +kernel
theorem projection15valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (757+t.val) = true := by decide +kernel
theorem projection15valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (773+t.val) = true := by decide +kernel
theorem projection15valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (789+t.val) = true := by decide +kernel
theorem projection15valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (805+t.val) = true := by decide +kernel
theorem projection15valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap15 (821+t.val) = true := by decide +kernel
end Smale7.C07
