/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhaseData
import PhasePropagation
import GaussBrackets

namespace SphericalLogEnergy.Gauss
open Finset

def piMid : ℚ := 314159265358979323846264338327950288419715 / 10^41

def inputAngle (r : PhaseRow) : ℚ := r.angle / (phaseScale:ℚ)

def approxNode (i : Fin 96) : ℚ := 2*(data[i.val]!.shiftedNumerator:ℚ) / denominator-1

def taylorDen : ℤ := phaseScale^31*(Nat.factorial 31:ℤ)

def taylorNum (part : ℕ → ℤ) (angle : ℤ) : ℤ :=
  ∑ k ∈ range 32, part k*angle^k*phaseScale^(31-k)*(Nat.factorial 31/k.factorial:ℕ)

theorem taylor_scaled (part : ℕ → ℤ) (r : PhaseRow) :
    trigCoefficient part (inputAngle r)*(taylorDen:ℚ) = (taylorNum part r.angle:ℚ) := by
  unfold trigCoefficient inputAngle taylorNum taylorDen
  rw [sum_mul,Int.cast_sum]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ 31 := by have := mem_range.mp hk; omega
  have hpow : (phaseScale:ℚ)^31 = (phaseScale:ℚ)^k*(phaseScale:ℚ)^(31-k) := by
    rw [← pow_add,Nat.add_sub_of_le h]
  have hD : (phaseScale:ℚ) ≠ 0 := by norm_num [phaseScale]
  have hF : (k.factorial:ℚ) ≠ 0 := by positivity
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [Nat.cast_div_charZero (Nat.factorial_dvd_factorial h), hpow, div_pow]
  field_simp
  <;> ring

def roundedTaylor (part : ℕ → ℤ) (angle val : ℤ) : Prop :=
  |val*taylorDen-phaseScale*taylorNum part angle| ≤ taylorDen

instance (part : ℕ → ℤ) (angle val : ℤ) : Decidable (roundedTaylor part angle val) := by
  unfold roundedTaylor
  infer_instance

def PhaseRow.inputCheck (r : PhaseRow) (i : Fin 96) : Bool := decide (
  |inputAngle r| ≤ 1/16 ∧ |inputAngle r-piMid*approxNode i/64| ≤ 1/(phaseScale:ℚ) ∧
  roundedTaylor iRe r.angle r.center.x ∧ roundedTaylor iIm r.angle r.center.y)

def PhaseRow.outputCheck (r : PhaseRow) (k : Fin 12) : Bool := Id.run do
  let j := k.val+1
  let v := (r.center.squareSteps 6).powers j
  let e : ℤ := powerError j
  let b := r.bounds[k.val]!
  return decide (b.reLo*phaseScale ≤ (v.x-e:ℤ) ∧ (v.x+e:ℤ) ≤ b.reHi*phaseScale ∧
    b.imLo*phaseScale ≤ (v.y-e:ℤ) ∧ (v.y+e:ℤ) ≤ b.imHi*phaseScale)

set_option maxHeartbeats 0 in
theorem all_phase_inputs : ∀ i : Fin 96, phaseRows[i.val]!.inputCheck i = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem all_phase_outputs : ∀ (i : Fin 96) (k : Fin 12), phaseRows[i.val]!.outputCheck k = true := by
  decide +kernel

end SphericalLogEnergy.Gauss
