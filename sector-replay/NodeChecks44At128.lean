/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots44
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection44valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (197+t.val) = true := by decide +kernel
theorem projection44valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (213+t.val) = true := by decide +kernel
theorem projection44valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (229+t.val) = true := by decide +kernel
theorem projection44valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (245+t.val) = true := by decide +kernel
theorem projection44valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (261+t.val) = true := by decide +kernel
theorem projection44valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (277+t.val) = true := by decide +kernel
theorem projection44valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (293+t.val) = true := by decide +kernel
theorem projection44valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap44 (309+t.val) = true := by decide +kernel
end Smale7.C07
