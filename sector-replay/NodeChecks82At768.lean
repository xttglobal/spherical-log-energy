/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots82
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection82valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (837+t.val) = true := by decide +kernel
theorem projection82valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (853+t.val) = true := by decide +kernel
theorem projection82valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (869+t.val) = true := by decide +kernel
theorem projection82valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (885+t.val) = true := by decide +kernel
theorem projection82valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (901+t.val) = true := by decide +kernel
theorem projection82valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (917+t.val) = true := by decide +kernel
theorem projection82valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (933+t.val) = true := by decide +kernel
theorem projection82valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap82 (949+t.val) = true := by decide +kernel
end Smale7.C07
