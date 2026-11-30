/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots88
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection88valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (197+t.val) = true := by decide +kernel
theorem projection88valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (213+t.val) = true := by decide +kernel
theorem projection88valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (229+t.val) = true := by decide +kernel
theorem projection88valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (245+t.val) = true := by decide +kernel
theorem projection88valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (261+t.val) = true := by decide +kernel
theorem projection88valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (277+t.val) = true := by decide +kernel
theorem projection88valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (293+t.val) = true := by decide +kernel
theorem projection88valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap88 (309+t.val) = true := by decide +kernel
end Smale7.C07
