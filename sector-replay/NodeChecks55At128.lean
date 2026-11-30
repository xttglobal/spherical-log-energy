/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots55
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection55valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (197+t.val) = true := by decide +kernel
theorem projection55valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (213+t.val) = true := by decide +kernel
theorem projection55valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (229+t.val) = true := by decide +kernel
theorem projection55valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (245+t.val) = true := by decide +kernel
theorem projection55valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (261+t.val) = true := by decide +kernel
theorem projection55valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (277+t.val) = true := by decide +kernel
theorem projection55valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (293+t.val) = true := by decide +kernel
theorem projection55valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap55 (309+t.val) = true := by decide +kernel
end Smale7.C07
