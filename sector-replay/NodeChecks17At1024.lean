/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots17
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection17valid1024 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (1093+t.val) = true := by decide +kernel
theorem projection17valid1040 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (1109+t.val) = true := by decide +kernel
theorem projection17valid1056 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (1125+t.val) = true := by decide +kernel
theorem projection17valid1072 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (1141+t.val) = true := by decide +kernel
theorem projection17valid1088 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (1157+t.val) = true := by decide +kernel
theorem projection17valid1104 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (1173+t.val) = true := by decide +kernel
theorem projection17valid1120 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (1189+t.val) = true := by decide +kernel
theorem projection17valid1136 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap17 (1205+t.val) = true := by decide +kernel
end Smale7.C07
