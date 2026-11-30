/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots63
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection63valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (325+t.val) = true := by decide +kernel
theorem projection63valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (341+t.val) = true := by decide +kernel
theorem projection63valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (357+t.val) = true := by decide +kernel
theorem projection63valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (373+t.val) = true := by decide +kernel
theorem projection63valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (389+t.val) = true := by decide +kernel
theorem projection63valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (405+t.val) = true := by decide +kernel
theorem projection63valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (421+t.val) = true := by decide +kernel
theorem projection63valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap63 (437+t.val) = true := by decide +kernel
end Smale7.C07
