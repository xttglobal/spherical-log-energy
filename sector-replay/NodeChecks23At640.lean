/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots23
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection23valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (709+t.val) = true := by decide +kernel
theorem projection23valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (725+t.val) = true := by decide +kernel
theorem projection23valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (741+t.val) = true := by decide +kernel
theorem projection23valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (757+t.val) = true := by decide +kernel
theorem projection23valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (773+t.val) = true := by decide +kernel
theorem projection23valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (789+t.val) = true := by decide +kernel
theorem projection23valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (805+t.val) = true := by decide +kernel
theorem projection23valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap23 (821+t.val) = true := by decide +kernel
end Smale7.C07
