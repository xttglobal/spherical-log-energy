/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots63
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection63valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (581+t.val) = true := by decide +kernel
theorem projection63valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (597+t.val) = true := by decide +kernel
theorem projection63valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (613+t.val) = true := by decide +kernel
theorem projection63valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (629+t.val) = true := by decide +kernel
theorem projection63valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (645+t.val) = true := by decide +kernel
theorem projection63valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (661+t.val) = true := by decide +kernel
theorem projection63valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (677+t.val) = true := by decide +kernel
theorem projection63valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (693+t.val) = true := by decide +kernel
end Smale7.C07
