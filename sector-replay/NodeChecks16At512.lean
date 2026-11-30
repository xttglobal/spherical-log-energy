/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots16
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection16valid512 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (581+t.val) = true := by decide +kernel
theorem projection16valid528 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (597+t.val) = true := by decide +kernel
theorem projection16valid544 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (613+t.val) = true := by decide +kernel
theorem projection16valid560 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (629+t.val) = true := by decide +kernel
theorem projection16valid576 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (645+t.val) = true := by decide +kernel
theorem projection16valid592 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (661+t.val) = true := by decide +kernel
theorem projection16valid608 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (677+t.val) = true := by decide +kernel
theorem projection16valid624 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (693+t.val) = true := by decide +kernel
end Smale7.C07
