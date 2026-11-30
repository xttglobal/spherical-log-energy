/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots89
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection89valid0 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (69+t.val) = true := by decide +kernel
theorem projection89valid16 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (85+t.val) = true := by decide +kernel
theorem projection89valid32 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (101+t.val) = true := by decide +kernel
theorem projection89valid48 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (117+t.val) = true := by decide +kernel
theorem projection89valid64 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (133+t.val) = true := by decide +kernel
theorem projection89valid80 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (149+t.val) = true := by decide +kernel
theorem projection89valid96 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (165+t.val) = true := by decide +kernel
theorem projection89valid112 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (181+t.val) = true := by decide +kernel
end Smale7.C07
