/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots33
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection33valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (69+t.val) = true := by decide +kernel
theorem projection33valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (85+t.val) = true := by decide +kernel
theorem projection33valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (101+t.val) = true := by decide +kernel
theorem projection33valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (117+t.val) = true := by decide +kernel
theorem projection33valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (133+t.val) = true := by decide +kernel
theorem projection33valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (149+t.val) = true := by decide +kernel
theorem projection33valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (165+t.val) = true := by decide +kernel
theorem projection33valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap33 (181+t.val) = true := by decide +kernel
end Smale7.C07
