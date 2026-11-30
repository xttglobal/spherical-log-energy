/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots13
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection13valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (325+t.val) = true := by decide +kernel
theorem projection13valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (341+t.val) = true := by decide +kernel
theorem projection13valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (357+t.val) = true := by decide +kernel
theorem projection13valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (373+t.val) = true := by decide +kernel
theorem projection13valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (389+t.val) = true := by decide +kernel
theorem projection13valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (405+t.val) = true := by decide +kernel
theorem projection13valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (421+t.val) = true := by decide +kernel
theorem projection13valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap13 (437+t.val) = true := by decide +kernel
end Smale7.C07
