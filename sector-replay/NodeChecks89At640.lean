/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots89
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection89valid640 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (709+t.val) = true := by decide +kernel
theorem projection89valid656 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (725+t.val) = true := by decide +kernel
theorem projection89valid672 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (741+t.val) = true := by decide +kernel
theorem projection89valid688 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (757+t.val) = true := by decide +kernel
theorem projection89valid704 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (773+t.val) = true := by decide +kernel
theorem projection89valid720 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (789+t.val) = true := by decide +kernel
theorem projection89valid736 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (805+t.val) = true := by decide +kernel
theorem projection89valid752 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (821+t.val) = true := by decide +kernel
end Smale7.C07
