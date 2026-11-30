/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots66
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection66valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (197+t.val) = true := by decide +kernel
theorem projection66valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (213+t.val) = true := by decide +kernel
theorem projection66valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (229+t.val) = true := by decide +kernel
theorem projection66valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (245+t.val) = true := by decide +kernel
theorem projection66valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (261+t.val) = true := by decide +kernel
theorem projection66valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (277+t.val) = true := by decide +kernel
theorem projection66valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (293+t.val) = true := by decide +kernel
theorem projection66valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap66 (309+t.val) = true := by decide +kernel
end Smale7.C07
