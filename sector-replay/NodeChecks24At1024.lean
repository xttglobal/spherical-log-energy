/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots24
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection24valid1024 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1093+t.val) = true := by decide +kernel
theorem projection24valid1040 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1109+t.val) = true := by decide +kernel
theorem projection24valid1056 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1125+t.val) = true := by decide +kernel
theorem projection24valid1072 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1141+t.val) = true := by decide +kernel
theorem projection24valid1088 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1157+t.val) = true := by decide +kernel
theorem projection24valid1104 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1173+t.val) = true := by decide +kernel
theorem projection24valid1120 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1189+t.val) = true := by decide +kernel
theorem projection24valid1136 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap24 (1205+t.val) = true := by decide +kernel
end Smale7.C07
