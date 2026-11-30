/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots82
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection82valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (709+t.val) = true := by decide +kernel
theorem projection82valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (725+t.val) = true := by decide +kernel
theorem projection82valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (741+t.val) = true := by decide +kernel
theorem projection82valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (757+t.val) = true := by decide +kernel
theorem projection82valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (773+t.val) = true := by decide +kernel
theorem projection82valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (789+t.val) = true := by decide +kernel
theorem projection82valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (805+t.val) = true := by decide +kernel
theorem projection82valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (821+t.val) = true := by decide +kernel
end Smale7.C07
