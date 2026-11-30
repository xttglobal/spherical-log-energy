/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots54
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection54valid128 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (197+t.val) = true := by decide +kernel
theorem projection54valid144 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (213+t.val) = true := by decide +kernel
theorem projection54valid160 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (229+t.val) = true := by decide +kernel
theorem projection54valid176 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (245+t.val) = true := by decide +kernel
theorem projection54valid192 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (261+t.val) = true := by decide +kernel
theorem projection54valid208 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (277+t.val) = true := by decide +kernel
theorem projection54valid224 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (293+t.val) = true := by decide +kernel
theorem projection54valid240 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (309+t.val) = true := by decide +kernel
end Smale7.C07
