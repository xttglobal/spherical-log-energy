/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots63
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection63valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (197+t.val) = true := by decide +kernel
theorem projection63valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (213+t.val) = true := by decide +kernel
theorem projection63valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (229+t.val) = true := by decide +kernel
theorem projection63valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (245+t.val) = true := by decide +kernel
theorem projection63valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (261+t.val) = true := by decide +kernel
theorem projection63valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (277+t.val) = true := by decide +kernel
theorem projection63valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (293+t.val) = true := by decide +kernel
theorem projection63valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (309+t.val) = true := by decide +kernel
end Smale7.C07
