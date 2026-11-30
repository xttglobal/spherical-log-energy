/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots76
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection76valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (197+t.val) = true := by decide +kernel
theorem projection76valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (213+t.val) = true := by decide +kernel
theorem projection76valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (229+t.val) = true := by decide +kernel
theorem projection76valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (245+t.val) = true := by decide +kernel
theorem projection76valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (261+t.val) = true := by decide +kernel
theorem projection76valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (277+t.val) = true := by decide +kernel
theorem projection76valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (293+t.val) = true := by decide +kernel
theorem projection76valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap76 (309+t.val) = true := by decide +kernel
end Smale7.C07
