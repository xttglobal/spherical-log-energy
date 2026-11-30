/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots4
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection4valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (709+t.val) = true := by decide +kernel
theorem projection4valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (725+t.val) = true := by decide +kernel
theorem projection4valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (741+t.val) = true := by decide +kernel
theorem projection4valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (757+t.val) = true := by decide +kernel
theorem projection4valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (773+t.val) = true := by decide +kernel
theorem projection4valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (789+t.val) = true := by decide +kernel
theorem projection4valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (805+t.val) = true := by decide +kernel
theorem projection4valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap4 (821+t.val) = true := by decide +kernel
end Smale7.C07
