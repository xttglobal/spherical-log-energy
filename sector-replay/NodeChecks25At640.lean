/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots25
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection25valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (709+t.val) = true := by decide +kernel
theorem projection25valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (725+t.val) = true := by decide +kernel
theorem projection25valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (741+t.val) = true := by decide +kernel
theorem projection25valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (757+t.val) = true := by decide +kernel
theorem projection25valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (773+t.val) = true := by decide +kernel
theorem projection25valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (789+t.val) = true := by decide +kernel
theorem projection25valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (805+t.val) = true := by decide +kernel
theorem projection25valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (821+t.val) = true := by decide +kernel
end Smale7.C07
