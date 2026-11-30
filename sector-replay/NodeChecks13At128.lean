/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots13
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection13valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (197+t.val) = true := by decide +kernel
theorem projection13valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (213+t.val) = true := by decide +kernel
theorem projection13valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (229+t.val) = true := by decide +kernel
theorem projection13valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (245+t.val) = true := by decide +kernel
theorem projection13valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (261+t.val) = true := by decide +kernel
theorem projection13valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (277+t.val) = true := by decide +kernel
theorem projection13valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (293+t.val) = true := by decide +kernel
theorem projection13valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (309+t.val) = true := by decide +kernel
end Smale7.C07
