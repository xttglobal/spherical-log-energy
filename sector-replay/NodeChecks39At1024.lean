/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots39
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection39valid1024 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (1093+t.val) = true := by decide +kernel
theorem projection39valid1040 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (1109+t.val) = true := by decide +kernel
theorem projection39valid1056 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (1125+t.val) = true := by decide +kernel
theorem projection39valid1072 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (1141+t.val) = true := by decide +kernel
theorem projection39valid1088 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (1157+t.val) = true := by decide +kernel
theorem projection39valid1104 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (1173+t.val) = true := by decide +kernel
theorem projection39valid1120 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (1189+t.val) = true := by decide +kernel
theorem projection39valid1136 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap39 (1205+t.val) = true := by decide +kernel
end Smale7.C07
