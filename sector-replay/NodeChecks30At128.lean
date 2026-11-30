/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots30
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection30valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (197+t.val) = true := by decide +kernel
theorem projection30valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (213+t.val) = true := by decide +kernel
theorem projection30valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (229+t.val) = true := by decide +kernel
theorem projection30valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (245+t.val) = true := by decide +kernel
theorem projection30valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (261+t.val) = true := by decide +kernel
theorem projection30valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (277+t.val) = true := by decide +kernel
theorem projection30valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (293+t.val) = true := by decide +kernel
theorem projection30valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap30 (309+t.val) = true := by decide +kernel
end Smale7.C07
