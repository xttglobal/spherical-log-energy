/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgePart25Stage4
noncomputable section
namespace SphericalLogEnergy.Sector
open Smale7 Smale7.C07
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
theorem matchesAll25 (i : ℕ) (h : i < 38) : matches25 i = true := by
  by_cases h0 : i < 8
  · simpa only [show 0+(i-0)=i by omega] using checks25_0 ⟨i-0,by omega⟩
  by_cases h8 : i < 16
  · simpa only [show 8+(i-8)=i by omega] using checks25_8 ⟨i-8,by omega⟩
  by_cases h16 : i < 24
  · simpa only [show 16+(i-16)=i by omega] using checks25_16 ⟨i-16,by omega⟩
  by_cases h24 : i < 32
  · simpa only [show 24+(i-24)=i by omega] using checks25_24 ⟨i-24,by omega⟩
  by_cases h32 : i < 38
  · simpa only [show 32+(i-32)=i by omega] using checks25_32 ⟨i-32,by omega⟩
  omega
end SphericalLogEnergy.Sector
