/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots92
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection92valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (69+t.val) = true := by decide +kernel
theorem projection92valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (85+t.val) = true := by decide +kernel
theorem projection92valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (101+t.val) = true := by decide +kernel
theorem projection92valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (117+t.val) = true := by decide +kernel
theorem projection92valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (133+t.val) = true := by decide +kernel
theorem projection92valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (149+t.val) = true := by decide +kernel
theorem projection92valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (165+t.val) = true := by decide +kernel
theorem projection92valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (181+t.val) = true := by decide +kernel
end Smale7.C07
