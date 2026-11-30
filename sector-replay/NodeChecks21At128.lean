/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots21
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection21valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (197+t.val) = true := by decide +kernel
theorem projection21valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (213+t.val) = true := by decide +kernel
theorem projection21valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (229+t.val) = true := by decide +kernel
theorem projection21valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (245+t.val) = true := by decide +kernel
theorem projection21valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (261+t.val) = true := by decide +kernel
theorem projection21valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (277+t.val) = true := by decide +kernel
theorem projection21valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (293+t.val) = true := by decide +kernel
theorem projection21valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap21 (309+t.val) = true := by decide +kernel
end Smale7.C07
