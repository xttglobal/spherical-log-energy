/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots89
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection89valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (581+t.val) = true := by decide +kernel
theorem projection89valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (597+t.val) = true := by decide +kernel
theorem projection89valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (613+t.val) = true := by decide +kernel
theorem projection89valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (629+t.val) = true := by decide +kernel
theorem projection89valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (645+t.val) = true := by decide +kernel
theorem projection89valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (661+t.val) = true := by decide +kernel
theorem projection89valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (677+t.val) = true := by decide +kernel
theorem projection89valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (693+t.val) = true := by decide +kernel
end Smale7.C07
