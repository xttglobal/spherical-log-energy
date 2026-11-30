/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots63
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection63valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (69+t.val) = true := by decide +kernel
theorem projection63valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (85+t.val) = true := by decide +kernel
theorem projection63valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (101+t.val) = true := by decide +kernel
theorem projection63valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (117+t.val) = true := by decide +kernel
theorem projection63valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (133+t.val) = true := by decide +kernel
theorem projection63valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (149+t.val) = true := by decide +kernel
theorem projection63valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (165+t.val) = true := by decide +kernel
theorem projection63valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (181+t.val) = true := by decide +kernel
end Smale7.C07
