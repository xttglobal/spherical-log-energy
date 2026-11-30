/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots54
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection54valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (69+t.val) = true := by decide +kernel
theorem projection54valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (85+t.val) = true := by decide +kernel
theorem projection54valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (101+t.val) = true := by decide +kernel
theorem projection54valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (117+t.val) = true := by decide +kernel
theorem projection54valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (133+t.val) = true := by decide +kernel
theorem projection54valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (149+t.val) = true := by decide +kernel
theorem projection54valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (165+t.val) = true := by decide +kernel
theorem projection54valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (181+t.val) = true := by decide +kernel
end Smale7.C07
