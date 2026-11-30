/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeSlots65
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem projection65valid1152 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (1221+t.val) = true := by decide +kernel
theorem projection65valid1168 : ∀ t : Fin 16, projectionCheck weightedLookup sectorLookup nodeMap65 (1237+t.val) = true := by decide +kernel
theorem projection65valid1184 : ∀ t : Fin 5, projectionCheck weightedLookup sectorLookup nodeMap65 (1253+t.val) = true := by decide +kernel
end Smale7.C07
