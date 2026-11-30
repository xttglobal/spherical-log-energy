/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgePart15Stage12
noncomputable section
namespace SphericalLogEnergy.Sector
open Smale7 Smale7.C07
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
theorem matchesAll15 (i : ℕ) (h : i < 100) : matches15 i = true := by
  by_cases h0 : i < 8
  · simpa only [show 0+(i-0)=i by omega] using checks15_0 ⟨i-0,by omega⟩
  by_cases h8 : i < 16
  · simpa only [show 8+(i-8)=i by omega] using checks15_8 ⟨i-8,by omega⟩
  by_cases h16 : i < 24
  · simpa only [show 16+(i-16)=i by omega] using checks15_16 ⟨i-16,by omega⟩
  by_cases h24 : i < 32
  · simpa only [show 24+(i-24)=i by omega] using checks15_24 ⟨i-24,by omega⟩
  by_cases h32 : i < 40
  · simpa only [show 32+(i-32)=i by omega] using checks15_32 ⟨i-32,by omega⟩
  by_cases h40 : i < 48
  · simpa only [show 40+(i-40)=i by omega] using checks15_40 ⟨i-40,by omega⟩
  by_cases h48 : i < 56
  · simpa only [show 48+(i-48)=i by omega] using checks15_48 ⟨i-48,by omega⟩
  by_cases h56 : i < 64
  · simpa only [show 56+(i-56)=i by omega] using checks15_56 ⟨i-56,by omega⟩
  by_cases h64 : i < 72
  · simpa only [show 64+(i-64)=i by omega] using checks15_64 ⟨i-64,by omega⟩
  by_cases h72 : i < 80
  · simpa only [show 72+(i-72)=i by omega] using checks15_72 ⟨i-72,by omega⟩
  by_cases h80 : i < 88
  · simpa only [show 80+(i-80)=i by omega] using checks15_80 ⟨i-80,by omega⟩
  by_cases h88 : i < 96
  · simpa only [show 88+(i-88)=i by omega] using checks15_88 ⟨i-88,by omega⟩
  by_cases h96 : i < 100
  · simpa only [show 96+(i-96)=i by omega] using checks15_96 ⟨i-96,by omega⟩
  omega
end SphericalLogEnergy.Sector
