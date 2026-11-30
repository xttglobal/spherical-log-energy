/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots72
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection72valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (581+t.val) = true := by decide +kernel
theorem projection72valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (597+t.val) = true := by decide +kernel
theorem projection72valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (613+t.val) = true := by decide +kernel
theorem projection72valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (629+t.val) = true := by decide +kernel
theorem projection72valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (645+t.val) = true := by decide +kernel
theorem projection72valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (661+t.val) = true := by decide +kernel
theorem projection72valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (677+t.val) = true := by decide +kernel
theorem projection72valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (693+t.val) = true := by decide +kernel
end Smale7.C07
