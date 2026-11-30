/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots13
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection13valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (581+t.val) = true := by decide +kernel
theorem projection13valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (597+t.val) = true := by decide +kernel
theorem projection13valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (613+t.val) = true := by decide +kernel
theorem projection13valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (629+t.val) = true := by decide +kernel
theorem projection13valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (645+t.val) = true := by decide +kernel
theorem projection13valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (661+t.val) = true := by decide +kernel
theorem projection13valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (677+t.val) = true := by decide +kernel
theorem projection13valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (693+t.val) = true := by decide +kernel
end Smale7.C07
