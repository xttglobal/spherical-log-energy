/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots93
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection93valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (709+t.val) = true := by decide +kernel
theorem projection93valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (725+t.val) = true := by decide +kernel
theorem projection93valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (741+t.val) = true := by decide +kernel
theorem projection93valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (757+t.val) = true := by decide +kernel
theorem projection93valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (773+t.val) = true := by decide +kernel
theorem projection93valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (789+t.val) = true := by decide +kernel
theorem projection93valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (805+t.val) = true := by decide +kernel
theorem projection93valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap93 (821+t.val) = true := by decide +kernel
end Smale7.C07
