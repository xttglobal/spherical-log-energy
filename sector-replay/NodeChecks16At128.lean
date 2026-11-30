/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots16
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection16valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (197+t.val) = true := by decide +kernel
theorem projection16valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (213+t.val) = true := by decide +kernel
theorem projection16valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (229+t.val) = true := by decide +kernel
theorem projection16valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (245+t.val) = true := by decide +kernel
theorem projection16valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (261+t.val) = true := by decide +kernel
theorem projection16valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (277+t.val) = true := by decide +kernel
theorem projection16valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (293+t.val) = true := by decide +kernel
theorem projection16valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap16 (309+t.val) = true := by decide +kernel
end Smale7.C07
