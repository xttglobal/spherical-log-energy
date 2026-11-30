/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots25
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection25valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (197+t.val) = true := by decide +kernel
theorem projection25valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (213+t.val) = true := by decide +kernel
theorem projection25valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (229+t.val) = true := by decide +kernel
theorem projection25valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (245+t.val) = true := by decide +kernel
theorem projection25valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (261+t.val) = true := by decide +kernel
theorem projection25valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (277+t.val) = true := by decide +kernel
theorem projection25valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (293+t.val) = true := by decide +kernel
theorem projection25valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap25 (309+t.val) = true := by decide +kernel
end Smale7.C07
