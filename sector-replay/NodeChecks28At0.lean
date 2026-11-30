/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots28
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection28valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (69+t.val) = true := by decide +kernel
theorem projection28valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (85+t.val) = true := by decide +kernel
theorem projection28valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (101+t.val) = true := by decide +kernel
theorem projection28valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (117+t.val) = true := by decide +kernel
theorem projection28valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (133+t.val) = true := by decide +kernel
theorem projection28valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (149+t.val) = true := by decide +kernel
theorem projection28valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (165+t.val) = true := by decide +kernel
theorem projection28valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap28 (181+t.val) = true := by decide +kernel
end Smale7.C07
