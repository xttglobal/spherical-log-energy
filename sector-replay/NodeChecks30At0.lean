/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots30
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection30valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (69+t.val) = true := by decide +kernel
theorem projection30valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (85+t.val) = true := by decide +kernel
theorem projection30valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (101+t.val) = true := by decide +kernel
theorem projection30valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (117+t.val) = true := by decide +kernel
theorem projection30valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (133+t.val) = true := by decide +kernel
theorem projection30valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (149+t.val) = true := by decide +kernel
theorem projection30valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (165+t.val) = true := by decide +kernel
theorem projection30valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (181+t.val) = true := by decide +kernel
end Smale7.C07
