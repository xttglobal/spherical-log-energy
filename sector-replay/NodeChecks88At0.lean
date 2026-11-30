/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots88
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection88valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (69+t.val) = true := by decide +kernel
theorem projection88valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (85+t.val) = true := by decide +kernel
theorem projection88valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (101+t.val) = true := by decide +kernel
theorem projection88valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (117+t.val) = true := by decide +kernel
theorem projection88valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (133+t.val) = true := by decide +kernel
theorem projection88valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (149+t.val) = true := by decide +kernel
theorem projection88valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (165+t.val) = true := by decide +kernel
theorem projection88valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (181+t.val) = true := by decide +kernel
end Smale7.C07
