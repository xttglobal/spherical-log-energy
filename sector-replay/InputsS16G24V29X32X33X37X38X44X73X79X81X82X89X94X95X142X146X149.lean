/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TraceS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N0
import TraceS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N1
import TraceS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N2
import TraceS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N3
namespace Smale7.Fast
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def boxS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 : Sector.Box := ⟨(682833680766485/2251799813685248),(3302686897567789/9007199254740992),(0/1),(4998995586381251/36028797018963968),(4998995586381251/36028797018963968),(8748242276167189/18014398509481984)⟩
def groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (i : ℕ) : ℕ → LeafTrace.Box := (if i < 48 then (if i < 24 then S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N0 else S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N1) else (if i < 72 then S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N2 else S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N3))
def lowerS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (i : Fin 96) : ℚ := (if i.val < 48 then (if i.val < 24 then S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N0Lower else S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N1Lower) else (if i.val < 72 then S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N2Lower else S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N3Lower))
theorem groupEstimateS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (i : Fin 96) (v : ℕ → ℝ)
    (hv : ∀ j, j<69 → FixedInterval.contains FixedTrace.scale (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 i.val j).bounds (v j)) :
    (lowerS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 i:ℝ) ≤ runReal weightedNode.code 69 v 1256 := by
  revert hv
  unfold groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 lowerS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149
  split_ifs
  · exact S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N0Bound v
  · exact S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N1Bound v
  · exact S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N2Bound v
  · exact S16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149N3Bound v
theorem pCheckS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (i : Fin 96) : ∀ j : Fin 3,encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 i.val j.val)) (parameters boxS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 j.val) = true := by
  unfold groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149
  split_ifs <;> decide +kernel
private theorem c0 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (0+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨0+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c8 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (8+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨8+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c16 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (16+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨16+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c24 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (24+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨24+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c32 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (32+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨32+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c40 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (40+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨40+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c48 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (48+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨48+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c56 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (56+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨56+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c64 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (64+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨64+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c72 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (72+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨72+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c80 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (80+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨80+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c88 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (88+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨88+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
theorem constCheckS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 (i : Fin 96) : ∀ j : Fin 66, encloses (endpoints (groupS16G24V29X32X33X37X38X44X73X79X81X82X89X94X95X142X146X149 i.val (3+j.val))) (layoutBounds (fullSlot i (3+j.val)-3)) = true := by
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
