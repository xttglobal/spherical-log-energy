/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots80
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection80valid1024 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1093+t.val) = true := by decide +kernel
theorem projection80valid1040 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1109+t.val) = true := by decide +kernel
theorem projection80valid1056 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1125+t.val) = true := by decide +kernel
theorem projection80valid1072 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1141+t.val) = true := by decide +kernel
theorem projection80valid1088 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1157+t.val) = true := by decide +kernel
theorem projection80valid1104 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1173+t.val) = true := by decide +kernel
theorem projection80valid1120 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1189+t.val) = true := by decide +kernel
theorem projection80valid1136 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap80 (1205+t.val) = true := by decide +kernel
end Smale7.C07
