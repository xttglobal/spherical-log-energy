/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots92
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection92valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (197+t.val) = true := by decide +kernel
theorem projection92valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (213+t.val) = true := by decide +kernel
theorem projection92valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (229+t.val) = true := by decide +kernel
theorem projection92valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (245+t.val) = true := by decide +kernel
theorem projection92valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (261+t.val) = true := by decide +kernel
theorem projection92valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (277+t.val) = true := by decide +kernel
theorem projection92valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (293+t.val) = true := by decide +kernel
theorem projection92valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap92 (309+t.val) = true := by decide +kernel
end Smale7.C07
