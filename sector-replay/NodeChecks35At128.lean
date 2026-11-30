/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots35
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection35valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (197+t.val) = true := by decide +kernel
theorem projection35valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (213+t.val) = true := by decide +kernel
theorem projection35valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (229+t.val) = true := by decide +kernel
theorem projection35valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (245+t.val) = true := by decide +kernel
theorem projection35valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (261+t.val) = true := by decide +kernel
theorem projection35valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (277+t.val) = true := by decide +kernel
theorem projection35valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (293+t.val) = true := by decide +kernel
theorem projection35valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap35 (309+t.val) = true := by decide +kernel
end Smale7.C07
