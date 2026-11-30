/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TraceS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761N0
import TraceS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761N1
namespace Smale7.Fast
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def boxS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 : Sector.Box := ⟨(3302686897567789/9007199254740992),(7367176694471377/18014398509481984),(0/1),(4998995586381251/36028797018963968),(0/1),(4998995586381251/18014398509481984)⟩
def groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (i : ℕ) : ℕ → LeafTrace.Box := (if i < 48 then S8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761N0 else S8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761N1)
def lowerS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (i : Fin 96) : ℚ := (if i.val < 48 then S8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761N0Lower else S8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761N1Lower)
theorem groupEstimateS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (i : Fin 96) (v : ℕ → ℝ)
    (hv : ∀ j, j<69 → FixedInterval.contains FixedTrace.scale (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 i.val j).bounds (v j)) :
    (lowerS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 i:ℝ) ≤ runReal weightedNode.code 69 v 1256 := by
  revert hv
  unfold groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 lowerS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761
  split_ifs
  · exact S8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761N0Bound v
  · exact S8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761N1Bound v
theorem pCheckS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (i : Fin 96) : ∀ j : Fin 3,encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 i.val j.val)) (parameters boxS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 j.val) = true := by
  unfold groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761
  split_ifs <;> decide +kernel
private theorem c0 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (0+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨0+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c8 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (8+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨8+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c16 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (16+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨16+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c24 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (24+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨24+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c32 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (32+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨32+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c40 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (40+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨40+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c48 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (48+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨48+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c56 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (56+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨56+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c64 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (64+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨64+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c72 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (72+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨72+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c80 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (80+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨80+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
private theorem c88 : ∀ i : Fin 8, ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (88+i.val) (3+j.val))) (layoutBounds (fullSlot (⟨88+i.val,by omega⟩ : Fin 96) (3+j.val)-3)) = true := by decide +kernel
theorem constCheckS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 (i : Fin 96) : ∀ j : Fin 66, encloses (endpoints (groupS8G48V2717X2718X2721X2722X2724X2726X2727X2746X2747X2751X2752X2754X2758X2761 i.val (3+j.val))) (layoutBounds (fullSlot i (3+j.val)-3)) = true := by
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
