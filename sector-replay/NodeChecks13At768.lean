/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots13
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection13valid768 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (837+t.val) = true := by decide +kernel
theorem projection13valid784 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (853+t.val) = true := by decide +kernel
theorem projection13valid800 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (869+t.val) = true := by decide +kernel
theorem projection13valid816 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (885+t.val) = true := by decide +kernel
theorem projection13valid832 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (901+t.val) = true := by decide +kernel
theorem projection13valid848 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (917+t.val) = true := by decide +kernel
theorem projection13valid864 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (933+t.val) = true := by decide +kernel
theorem projection13valid880 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (949+t.val) = true := by decide +kernel
end Smale7.C07
