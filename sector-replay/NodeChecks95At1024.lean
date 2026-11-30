/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots95
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection95valid1024 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (1093+t.val) = true := by decide +kernel
theorem projection95valid1040 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (1109+t.val) = true := by decide +kernel
theorem projection95valid1056 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (1125+t.val) = true := by decide +kernel
theorem projection95valid1072 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (1141+t.val) = true := by decide +kernel
theorem projection95valid1088 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (1157+t.val) = true := by decide +kernel
theorem projection95valid1104 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (1173+t.val) = true := by decide +kernel
theorem projection95valid1120 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (1189+t.val) = true := by decide +kernel
theorem projection95valid1136 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap95 (1205+t.val) = true := by decide +kernel
end Smale7.C07
