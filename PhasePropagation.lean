/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussPhases
import PhaseRounding

noncomputable section
namespace SphericalLogEnergy.Gauss

def squareError : ℕ → ℕ
  | 0 => 8
  | n+1 => 3*squareError n+2

def powerError : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*powerError n+squareError 6+2

private theorem squareError_le (n : ℕ) (hn : n ≤ 6) : (squareError n:ℝ)/(phaseScale:ℝ) ≤ 1 := by
  interval_cases n <;> norm_num [squareError, phaseScale]

theorem GridComplex.square_accuracy (u : GridComplex) {z : ℂ} (hz : ‖z‖ = 1)
    (h : ‖z-u.value‖ ≤ 8/(phaseScale:ℝ)) (n : ℕ) (hn : n ≤ 6) :
    ‖z^(2^n)-(u.squareSteps n).value‖ ≤ (squareError n:ℝ)/(phaseScale:ℝ) := by
  induction n with
  | zero => simpa [squareSteps,squareError] using h
  | succ n ih =>
    have hl : n ≤ 6 := by omega
    have hr := phase_square_error (z := z^(2^n)) (a := (u.squareSteps n).value)
      (by rw [norm_pow,hz,one_pow]) (ih hl) (squareError_le n hl)
      (by simpa [pow_two] using (u.squareSteps n).mul_error (u.squareSteps n))
    rw [pow_succ (2:ℕ), pow_mul]
    apply hr.trans
    simp only [squareError,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring_nf <;> rfl

theorem GridComplex.power_accuracy (u : GridComplex) {z : ℂ} (hz : ‖z‖ = 1)
    (h : ‖z-u.value‖ ≤ (squareError 6:ℝ)/(phaseScale:ℝ)) (k : ℕ) :
    ‖z^k-(u.powers k).value‖ ≤ (powerError k:ℝ)/(phaseScale:ℝ) := by
  induction k with
  | zero =>
    have hs : (phaseScale:ℝ) ≠ 0 := by norm_num [phaseScale]
    simp [powers,value,powerError,hs]
    exact sub_self (1:ℂ)
  | succ k ih =>
    have hr := product_phase_error (z := z^k) (w := z)
      (by rw [norm_pow,hz,one_pow]) hz ih h (squareError_le 6 (le_refl _))
      ((u.powers k).mul_error u)
    rw [pow_succ]
    apply hr.trans
    simp only [powerError,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring_nf <;> rfl

theorem GridComplex.harmonic_accuracy (u : GridComplex) (t : ℝ)
    (h : ‖Complex.exp (((t/64:ℝ):ℂ)*Complex.I)-u.value‖ ≤ 8/(phaseScale:ℝ)) (k : ℕ) :
    ‖Complex.exp (((k*t:ℝ):ℂ)*Complex.I)-((u.squareSteps 6).powers k).value‖ ≤
      (powerError k:ℝ)/(phaseScale:ℝ) := by
  have hs := u.square_accuracy (Complex.norm_exp_ofReal_mul_I (t/64)) h 6 (le_refl _)
  have he : Complex.exp (((t/64:ℝ):ℂ)*Complex.I)^(2^6:ℕ) = Complex.exp ((t:ℂ)*Complex.I) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [he] at hs
  have hp := (u.squareSteps 6).power_accuracy (Complex.norm_exp_ofReal_mul_I t) hs k
  rw [← Complex.exp_nat_mul] at hp
  convert hp using 3 <;> push_cast <;> ring

end SphericalLogEnergy.Gauss
