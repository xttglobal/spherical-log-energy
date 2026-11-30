/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots16
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection16valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (69+t.val) = true := by decide +kernel
theorem projection16valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (85+t.val) = true := by decide +kernel
theorem projection16valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (101+t.val) = true := by decide +kernel
theorem projection16valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (117+t.val) = true := by decide +kernel
theorem projection16valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (133+t.val) = true := by decide +kernel
theorem projection16valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (149+t.val) = true := by decide +kernel
theorem projection16valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (165+t.val) = true := by decide +kernel
theorem projection16valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (181+t.val) = true := by decide +kernel
end Smale7.C07
