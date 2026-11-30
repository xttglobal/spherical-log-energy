/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatticeSector
import SectorConstantData
import GaussPi

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular

def Archive.Endpoints.contains (b : Archive.Endpoints) (x : ℝ) := (b.lo:ℝ) ≤ x ∧ x ≤ b.hi

def sqrt3Lo : ℚ := 17320508075688772935274463415058723669428 / 10^40
def sqrt3Hi : ℚ := 17320508075688772935274463415058723669429 / 10^40
def piLo : ℚ := 31415926535897932384626433832795028841971 / 10^40
def piHi : ℚ := 31415926535897932384626433832795028841972 / 10^40

theorem sqrt3_interval : (sqrt3Lo:ℝ) ≤ sqrt 3 ∧ sqrt 3 ≤ sqrt3Hi := by
  constructor
  · apply le_sqrt_of_sq_le
    norm_num [sqrt3Lo]
  · apply (sqrt_le_iff).mpr
    norm_num [sqrt3Hi]

theorem pi_interval : (piLo:ℝ) ≤ π ∧ π ≤ piHi := by
  norm_num [piLo,piHi]
  constructor <;> linarith only [Gauss.pi_lower_40,Gauss.pi_upper_40]

theorem edgeCosineCoeff_eq (j : ℕ) :
    edgeCosineCoeff j = (π^2*sqrt 3/2)^j/(2*j).factorial := by
  unfold edgeCosineCoeff spacing
  rw [pow_mul,div_pow,Real.sq_sqrt (by positivity)]
  congr 2
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

private def baseLo : ℚ := piLo^2*sqrt3Lo/2
private def baseHi : ℚ := piHi^2*sqrt3Hi/2

private theorem base_interval : (baseLo:ℝ) ≤ π^2*sqrt 3/2 ∧ π^2*sqrt 3/2 ≤ baseHi := by
  have hp := pi_interval
  have hs := sqrt3_interval
  have hp0 : 0 ≤ (piLo:ℝ) := by norm_num [piLo]
  have hs0 : 0 ≤ (sqrt3Lo:ℝ) := by norm_num [sqrt3Lo]
  unfold baseLo baseHi
  push_cast
  constructor
  · gcongr <;> first | exact hp.1 | exact hs.1
  · gcongr <;> first | exact hp.2 | exact hs.2

private theorem cosine_data : ∀ j : Fin 13,
    Archive.ccBounds[j.val]!.lo ≤ baseLo^j.val/(2*j.val).factorial ∧
    baseHi^j.val/(2*j.val).factorial ≤ Archive.ccBounds[j.val]!.hi := by decide +kernel

/-- Enclosure of every Taylor coefficient used by the archived edge evaluator. -/
theorem edge_cosine_enclosed (j : Fin 13) :
    Archive.ccBounds[j.val]!.contains (edgeCosineCoeff j.val) := by
  obtain ⟨h₁,h₂⟩ := cosine_data j
  have hl := (Rat.cast_le (K := ℝ)).mpr h₁
  have hh := (Rat.cast_le (K := ℝ)).mpr h₂
  push_cast at hl hh
  rw [edgeCosineCoeff_eq]
  refine ⟨hl.trans ?_,le_trans ?_ hh⟩
  · gcongr <;> first | exact base_interval.1 | norm_num [baseLo,piLo,sqrt3Lo]
  · gcongr <;> exact base_interval.2

theorem geometric_constants_enclosed :
    Archive.piBounds.contains π ∧ Archive.d2Bounds.contains (inradius^2) ∧
    Archive.r2Bounds.contains radiusSq ∧ Archive.sigma2Bounds.contains (1/π) := by
  have hp := pi_interval
  have hs := sqrt3_interval
  have hs₀ : 0 < sqrt 3 := by positivity
  have hr : inradius^2 = 1/(2*sqrt 3) := by
    rw [inradius,spacing,div_pow,sq_sqrt (by positivity)]
    ring
  rw [hr]
  unfold Archive.Endpoints.contains radiusSq
  norm_num [piLo,piHi,sqrt3Lo,sqrt3Hi] at hp hs
  rcases hp with ⟨hπl,hπh⟩
  rcases hs with ⟨hsl,hsh⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · norm_num [Archive.piBounds]; linarith
  · norm_num [Archive.piBounds]; linarith
  · apply (le_div_iff₀ (by positivity)).mpr
    norm_num [Archive.d2Bounds]; linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    norm_num [Archive.d2Bounds]; linarith
  · apply (le_div_iff₀ (by positivity)).mpr
    norm_num [Archive.r2Bounds]; linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    norm_num [Archive.r2Bounds]; linarith
  · apply (le_div_iff₀ pi_pos).mpr
    norm_num [Archive.sigma2Bounds]; linarith
  · apply (div_le_iff₀ pi_pos).mpr
    norm_num [Archive.sigma2Bounds]; linarith

end SphericalLogEnergy.Sector
