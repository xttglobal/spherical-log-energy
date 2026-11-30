/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots35
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection35valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (69+t.val) = true := by decide +kernel
theorem projection35valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (85+t.val) = true := by decide +kernel
theorem projection35valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (101+t.val) = true := by decide +kernel
theorem projection35valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (117+t.val) = true := by decide +kernel
theorem projection35valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (133+t.val) = true := by decide +kernel
theorem projection35valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (149+t.val) = true := by decide +kernel
theorem projection35valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (165+t.val) = true := by decide +kernel
theorem projection35valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (181+t.val) = true := by decide +kernel
end Smale7.C07
