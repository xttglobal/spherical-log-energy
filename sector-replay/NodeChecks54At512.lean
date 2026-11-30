/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots54
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection54valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (581+t.val) = true := by decide +kernel
theorem projection54valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (597+t.val) = true := by decide +kernel
theorem projection54valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (613+t.val) = true := by decide +kernel
theorem projection54valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (629+t.val) = true := by decide +kernel
theorem projection54valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (645+t.val) = true := by decide +kernel
theorem projection54valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (661+t.val) = true := by decide +kernel
theorem projection54valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (677+t.val) = true := by decide +kernel
theorem projection54valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (693+t.val) = true := by decide +kernel
end Smale7.C07
