/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

noncomputable section
namespace SphericalLogEnergy.Sector
open Finset Complex

def cosineTerm (n : ℕ) (z : ℂ) := z^n/(2*n).factorial
def cosineSum (z : ℂ) := ∑' n : ℕ, cosineTerm n z
def cosinePart (z : ℂ) := ∑ n ∈ range 13, cosineTerm n z

theorem cosineSum_sq (z : ℂ) : cosineSum (z^2) = Complex.cosh z := by
  simpa [cosineSum,cosineTerm,← pow_mul] using (Complex.hasSum_cosh z).tsum_eq

theorem factorial_tail (n : ℕ) :
    Nat.factorial 26 * 32^n ≤ (2*(n+13)).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1+13) = 2*(n+13)+1+1 by omega,pow_succ]
    calc
      _ = (Nat.factorial 26*32^n)*32 := by ring
      _ ≤ (2*(n+13)).factorial*32 := Nat.mul_le_mul_right _ ih
      _ ≤ _ := by
        rw [Nat.factorial_succ (2*(n+13)+1),Nat.factorial_succ (2*(n+13))]
        rw [show (2*(n+13)+1+1)*((2*(n+13)+1)*(2*(n+13)).factorial) =
          (2*(n+13)).factorial*((2*(n+13)+1+1)*(2*(n+13)+1)) by ring]
        apply Nat.mul_le_mul_left
        nlinarith

theorem term_tail_bound (z : ℂ) (hz : ‖z‖ ≤ 8) (n : ℕ) :
    ‖cosineTerm (n+13) z‖ ≤ (‖z‖^13/(Nat.factorial 26:ℝ))*(1/4)^n := by
  have ht : (Nat.factorial 26:ℝ)*32^n ≤ (2*(n+13)).factorial := by exact_mod_cast factorial_tail n
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hz n
  rw [cosineTerm,norm_div,norm_pow,Complex.norm_natCast,pow_add]
  calc
    _ ≤ (8^n*‖z‖^13)/((Nat.factorial 26:ℝ)*32^n) := by gcongr
    _ = (‖z‖^13/(Nat.factorial 26:ℝ))*((8:ℝ)/32)^n := by rw [div_pow]; ring
    _ = _ := by norm_num

theorem cosineSum_tail (z : ℂ) (hz : ‖z‖ ≤ 8) :
    ‖cosineSum z-cosinePart z‖ ≤ 2*‖z‖^13/(Nat.factorial 26:ℝ) := by
  have hgeo := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ)<1)).mul_left (‖z‖^13/(Nat.factorial 26:ℝ))
  have hs : Summable (fun n : ℕ => cosineTerm (n+13) z) :=
    Summable.of_norm_bounded hgeo.summable (term_tail_bound z hz)
  have ht : Summable (fun n : ℕ => cosineTerm n z) :=
    (summable_nat_add_iff (f := fun n => cosineTerm n z) 13).mp hs
  have htail : HasSum (fun n : ℕ => cosineTerm (n+13) z) (cosineSum z-cosinePart z) :=
    (hasSum_nat_add_iff' (f := fun n => cosineTerm n z) 13).mpr ht.hasSum
  apply (htail.norm_le_of_bounded hgeo (term_tail_bound z hz)).trans
  rw [show (1-(1/4:ℝ))⁻¹ = 4/3 by norm_num]
  calc
    _ ≤ (‖z‖^13/(Nat.factorial 26:ℝ))*2 := by gcongr; norm_num
    _ = _ := by ring

end SphericalLogEnergy.Sector
