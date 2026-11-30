/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots10
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection10valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (709+t.val) = true := by decide +kernel
theorem projection10valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (725+t.val) = true := by decide +kernel
theorem projection10valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (741+t.val) = true := by decide +kernel
theorem projection10valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (757+t.val) = true := by decide +kernel
theorem projection10valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (773+t.val) = true := by decide +kernel
theorem projection10valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (789+t.val) = true := by decide +kernel
theorem projection10valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (805+t.val) = true := by decide +kernel
theorem projection10valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap10 (821+t.val) = true := by decide +kernel
end Smale7.C07
