/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots19
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection19valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (197+t.val) = true := by decide +kernel
theorem projection19valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (213+t.val) = true := by decide +kernel
theorem projection19valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (229+t.val) = true := by decide +kernel
theorem projection19valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (245+t.val) = true := by decide +kernel
theorem projection19valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (261+t.val) = true := by decide +kernel
theorem projection19valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (277+t.val) = true := by decide +kernel
theorem projection19valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (293+t.val) = true := by decide +kernel
theorem projection19valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap19 (309+t.val) = true := by decide +kernel
end Smale7.C07
