/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots13
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection13valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (709+t.val) = true := by decide +kernel
theorem projection13valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (725+t.val) = true := by decide +kernel
theorem projection13valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (741+t.val) = true := by decide +kernel
theorem projection13valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (757+t.val) = true := by decide +kernel
theorem projection13valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (773+t.val) = true := by decide +kernel
theorem projection13valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (789+t.val) = true := by decide +kernel
theorem projection13valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (805+t.val) = true := by decide +kernel
theorem projection13valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (821+t.val) = true := by decide +kernel
end Smale7.C07
