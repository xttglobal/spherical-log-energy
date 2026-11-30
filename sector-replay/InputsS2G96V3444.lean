/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TraceS2G96V3444N0
namespace Smale7.Fast
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def boxS2G96V3444 : Sector.Box := ⟨(1937019536034819/4503599627370496),(3969264434486613/9007199254740992),(0/1),(4998995586381251/72057594037927936),(0/1),(4998995586381251/36028797018963968)⟩
def groupS2G96V3444 (i : ℕ) : ℕ → LeafTrace.Box := S2G96V3444N0
def lowerS2G96V3444 (i : Fin 96) : ℚ := S2G96V3444N0Lower
theorem groupEstimateS2G96V3444 (i : Fin 96) (v : ℕ → ℝ)
    (hv : ∀ j, j<69 → FixedInterval.contains FixedTrace.scale (groupS2G96V3444 i.val j).bounds (v j)) :
    (lowerS2G96V3444 i:ℝ) ≤ runReal weightedNode.code 69 v 1256 := by
  revert hv
  unfold groupS2G96V3444 lowerS2G96V3444
  first | exact S2G96V3444N0Bound v
theorem pCheckS2G96V3444 (i : Fin 96) : ∀ j : Fin 3,encloses (endpoints (groupS2G96V3444 i.val j.val)) (parameters boxS2G96V3444 j.val) = true := by
  unfold groupS2G96V3444
  decide +kernel
private theorem c0 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (0+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨0+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c8 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (8+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨8+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c16 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (16+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨16+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c24 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (24+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨24+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c32 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (32+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨32+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c40 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (40+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨40+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c48 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (48+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨48+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c56 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (56+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨56+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c64 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (64+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨64+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c72 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (72+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨72+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c80 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (80+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨80+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c88 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 (88+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨88+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
theorem constCheckS2G96V3444 (i : Fin 96) : ∀ j : Fin 66, encloses (endpoints (groupS2G96V3444 i.val (3+j.val))) (layoutBounds (fullSlot i (3+j.val)-3)) = true := by
  by_cases h : i.val < 8
  · let k : Fin 8 := ⟨i.val-0,by omega⟩
    have hk : 0+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c0 k
  by_cases h : i.val < 16
  · let k : Fin 8 := ⟨i.val-8,by omega⟩
    have hk : 8+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c8 k
  by_cases h : i.val < 24
  · let k : Fin 8 := ⟨i.val-16,by omega⟩
    have hk : 16+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c16 k
  by_cases h : i.val < 32
  · let k : Fin 8 := ⟨i.val-24,by omega⟩
    have hk : 24+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c24 k
  by_cases h : i.val < 40
  · let k : Fin 8 := ⟨i.val-32,by omega⟩
    have hk : 32+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c32 k
  by_cases h : i.val < 48
  · let k : Fin 8 := ⟨i.val-40,by omega⟩
    have hk : 40+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c40 k
  by_cases h : i.val < 56
  · let k : Fin 8 := ⟨i.val-48,by omega⟩
    have hk : 48+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c48 k
  by_cases h : i.val < 64
  · let k : Fin 8 := ⟨i.val-56,by omega⟩
    have hk : 56+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c56 k
  by_cases h : i.val < 72
  · let k : Fin 8 := ⟨i.val-64,by omega⟩
    have hk : 64+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c64 k
  by_cases h : i.val < 80
  · let k : Fin 8 := ⟨i.val-72,by omega⟩
    have hk : 72+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c72 k
  by_cases h : i.val < 88
  · let k : Fin 8 := ⟨i.val-80,by omega⟩
    have hk : 80+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c80 k
  by_cases h : i.val < 96
  · let k : Fin 8 := ⟨i.val-88,by omega⟩
    have hk : 88+k.val=i.val := by dsimp [k]; omega
    simpa only [hk] using c88 k
  omega
end Smale7.Fast
