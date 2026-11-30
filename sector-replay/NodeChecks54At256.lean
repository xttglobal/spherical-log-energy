/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots54
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection54valid256 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (325+t.val) = true := by decide +kernel
theorem projection54valid272 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (341+t.val) = true := by decide +kernel
theorem projection54valid288 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (357+t.val) = true := by decide +kernel
theorem projection54valid304 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (373+t.val) = true := by decide +kernel
theorem projection54valid320 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (389+t.val) = true := by decide +kernel
theorem projection54valid336 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (405+t.val) = true := by decide +kernel
theorem projection54valid352 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (421+t.val) = true := by decide +kernel
theorem projection54valid368 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap54 (437+t.val) = true := by decide +kernel
end Smale7.C07
