/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots77
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection77valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (197+t.val) = true := by decide +kernel
theorem projection77valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (213+t.val) = true := by decide +kernel
theorem projection77valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (229+t.val) = true := by decide +kernel
theorem projection77valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (245+t.val) = true := by decide +kernel
theorem projection77valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (261+t.val) = true := by decide +kernel
theorem projection77valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (277+t.val) = true := by decide +kernel
theorem projection77valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (293+t.val) = true := by decide +kernel
theorem projection77valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap77 (309+t.val) = true := by decide +kernel
end Smale7.C07
