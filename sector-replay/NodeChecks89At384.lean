/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots89
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection89valid384 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (453+t.val) = true := by decide +kernel
theorem projection89valid400 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (469+t.val) = true := by decide +kernel
theorem projection89valid416 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (485+t.val) = true := by decide +kernel
theorem projection89valid432 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (501+t.val) = true := by decide +kernel
theorem projection89valid448 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (517+t.val) = true := by decide +kernel
theorem projection89valid464 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (533+t.val) = true := by decide +kernel
theorem projection89valid480 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (549+t.val) = true := by decide +kernel
theorem projection89valid496 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (565+t.val) = true := by decide +kernel
end Smale7.C07
