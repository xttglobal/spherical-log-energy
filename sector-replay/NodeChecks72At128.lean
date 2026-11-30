/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots72
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection72valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (197+t.val) = true := by decide +kernel
theorem projection72valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (213+t.val) = true := by decide +kernel
theorem projection72valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (229+t.val) = true := by decide +kernel
theorem projection72valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (245+t.val) = true := by decide +kernel
theorem projection72valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (261+t.val) = true := by decide +kernel
theorem projection72valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (277+t.val) = true := by decide +kernel
theorem projection72valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (293+t.val) = true := by decide +kernel
theorem projection72valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap72 (309+t.val) = true := by decide +kernel
end Smale7.C07
