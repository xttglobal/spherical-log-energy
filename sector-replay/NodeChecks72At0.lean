/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots72
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection72valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (69+t.val) = true := by decide +kernel
theorem projection72valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (85+t.val) = true := by decide +kernel
theorem projection72valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (101+t.val) = true := by decide +kernel
theorem projection72valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (117+t.val) = true := by decide +kernel
theorem projection72valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (133+t.val) = true := by decide +kernel
theorem projection72valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (149+t.val) = true := by decide +kernel
theorem projection72valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (165+t.val) = true := by decide +kernel
theorem projection72valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (181+t.val) = true := by decide +kernel
end Smale7.C07
