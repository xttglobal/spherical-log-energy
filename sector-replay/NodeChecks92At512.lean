/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots92
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection92valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (581+t.val) = true := by decide +kernel
theorem projection92valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (597+t.val) = true := by decide +kernel
theorem projection92valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (613+t.val) = true := by decide +kernel
theorem projection92valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (629+t.val) = true := by decide +kernel
theorem projection92valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (645+t.val) = true := by decide +kernel
theorem projection92valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (661+t.val) = true := by decide +kernel
theorem projection92valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (677+t.val) = true := by decide +kernel
theorem projection92valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (693+t.val) = true := by decide +kernel
end Smale7.C07
