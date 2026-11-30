/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorCosine
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset

private def argLo : ℚ := -(piHi*sqrt3Hi)/64
private def argHi : ℚ := -(piLo*sqrt3Lo)/64
private def rootLo : ℚ := 91849221953746050771029732314713238887 / 10^38
private def rootHi : ℚ := 91849221953746050771029732314713238890 / 10^38

def nomeLo : ℚ := -(4333420509983129219221708983264420 / 10^36)
def nomeHi : ℚ := -(4333420509983129219221708983264418 / 10^36)

private def expPartial (x : ℚ) : ℚ := ∑ k ∈ range 32, x^k/k.factorial
private def expError (x : ℚ) : ℚ := |x|^32*(33/(Nat.factorial 32*32))

private theorem small_exp_bound (x : ℚ) (hx : |x| ≤ 1) :
    |exp (x:ℝ)-(expPartial x:ℝ)| ≤ (expError x:ℝ) := by
  have hx' := (Rat.cast_le (K := ℝ)).mpr hx
  push_cast at hx'
  have h := Real.exp_bound hx' (by decide : 0 < 32)
  unfold expPartial expError
  push_cast
  exact h

private theorem exp_witnesses :
    |argLo| ≤ 1 ∧ |argHi| ≤ 1 ∧ 0 ≤ rootLo ∧
    rootLo ≤ expPartial argLo-expError argLo ∧
    expPartial argHi+expError argHi ≤ rootHi ∧
    nomeLo ≤ -rootHi^64 ∧ -rootLo^64 ≤ nomeHi := by decide +kernel

/-- A rational enclosure for the signed nome of the equianharmonic lattice. -/
theorem nome_interval : (nomeLo:ℝ) ≤ nome ∧ nome ≤ (nomeHi:ℝ) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := exp_witnesses
  have h₄' := (Rat.cast_le (K := ℝ)).mpr h₄
  have h₅' := (Rat.cast_le (K := ℝ)).mpr h₅
  have h₆' := (Rat.cast_le (K := ℝ)).mpr h₆
  have h₇' := (Rat.cast_le (K := ℝ)).mpr h₇
  push_cast at h₄' h₅' h₆' h₇'
  have hl := (abs_le.mp (small_exp_bound argLo h₁)).1
  have hh := (abs_le.mp (small_exp_bound argHi h₂)).2
  let u := -(π*sqrt 3)/64
  have ha : (argLo:ℝ) ≤ u ∧ u ≤ (argHi:ℝ) := by
    dsimp [argLo,argHi,u]
    push_cast
    have hp₀ : 0 ≤ (piLo:ℝ) := by norm_num [piLo]
    have hs₀ : 0 ≤ (sqrt3Lo:ℝ) := by norm_num [sqrt3Lo]
    constructor
    · gcongr <;> first | exact pi_interval.2 | exact sqrt3_interval.2 | norm_num [piHi,sqrt3Hi]
    · gcongr <;> first | exact pi_interval.1 | exact sqrt3_interval.1
  have hrl : (rootLo:ℝ) ≤ exp u := le_trans (by linarith only [hl,h₄']) (exp_le_exp.mpr ha.1)
  have hrh : exp u ≤ (rootHi:ℝ) := (exp_le_exp.mpr ha.2).trans (by linarith only [hh,h₅'])
  have h0 : (0:ℝ) ≤ rootLo := by exact_mod_cast h₃
  have hpow : nome = -(exp u)^64 := by
    rw [← Real.exp_nat_mul]
    dsimp [nome,u]
    congr 2 <;> push_cast <;> ring
  rw [hpow]
  exact ⟨h₆'.trans (neg_le_neg (pow_le_pow_left₀ (exp_pos _).le hrh _)),
    (neg_le_neg (pow_le_pow_left₀ h0 hrl _)).trans h₇'⟩

end SphericalLogEnergy.Sector
