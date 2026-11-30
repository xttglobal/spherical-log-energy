/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots89
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection89valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (197+t.val) = true := by decide +kernel
theorem projection89valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (213+t.val) = true := by decide +kernel
theorem projection89valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (229+t.val) = true := by decide +kernel
theorem projection89valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (245+t.val) = true := by decide +kernel
theorem projection89valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (261+t.val) = true := by decide +kernel
theorem projection89valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (277+t.val) = true := by decide +kernel
theorem projection89valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (293+t.val) = true := by decide +kernel
theorem projection89valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap89 (309+t.val) = true := by decide +kernel
end Smale7.C07
