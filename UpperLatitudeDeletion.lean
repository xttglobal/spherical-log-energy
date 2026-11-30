/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EnergyDeletion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Sqrt

noncomputable section
namespace SphericalLogEnergy.Latitude
open Filter Real
open scoped Topology

private theorem delete_between_squares (D m n : ℕ) (hd : 0 < D) (hm : 2 ≤ m)
    (hn : 2 ≤ n) (lo : D*(m-1)^2 ≤ n) (hi : n ≤ D*m^2) (c : ℝ)
    (upper : normalizedCoefficient (D*m^2) ≤ c) :
    normalizedCoefficient n ≤ c + (4/(m:ℝ))*(log (D:ℝ)/2+log (m:ℝ)+|c+background|) := by
  let M := D*m^2
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hi' : (n:ℝ) ≤ M := by exact_mod_cast hi
  have lo' : (D:ℝ)*((m:ℝ)-1)^2 ≤ n := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] using
      (show (D:ℝ)*((m-1:ℕ):ℝ)^2 ≤ n by exact_mod_cast lo)
  have Mval : (M:ℝ) = (D:ℝ)*(m:ℝ)^2 := by simp [M]
  have pos : 0 < (M:ℝ)-1 := by linarith
  let b := ((M:ℝ)-n)/((M:ℝ)-1)
  have b0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hi') pos.le
  have b1 : b ≤ 1 := (div_le_one pos).mpr (by linarith)
  have bm : b ≤ 4/(m:ℝ) := by
    apply (div_le_div_iff₀ pos (by linarith : (0:ℝ)<m)).mpr
    rw [Mval]
    have step : ((D:ℝ)*(m:ℝ)^2-n)*m ≤ ((D:ℝ)*(m:ℝ)^2-(D:ℝ)*((m:ℝ)-1)^2)*m :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hd' (show (0:ℝ) ≤ (m:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_right hd' (show (0:ℝ) ≤ (m:ℝ) by positivity)]
  have hlog : log (M:ℝ) = log (D:ℝ) + 2*log (m:ℝ) := by
    rw [Mval,log_mul (by positivity) (by positivity),log_pow]; norm_num
  have non : 0 ≤ log (D:ℝ)/2+log (m:ℝ)+|c+background| :=
    by linarith [log_nonneg hd',log_nonneg (show (1:ℝ) ≤ m by linarith),abs_nonneg (c+background)]
  calc
    normalizedCoefficient n ≤ normalizedCoefficient M + b*(log (M:ℝ)/2-normalizedCoefficient M-background) :=
      upper_from_larger_configuration hn hi
    _ ≤ c + b*(log (M:ℝ)/2-c-background) := by nlinarith [mul_nonneg (sub_nonneg.mpr b1) (sub_nonneg.mpr upper)]
    _ ≤ c + b*(log (D:ℝ)/2+log (m:ℝ)+|c+background|) := by
      rw [hlog]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (c+background)]) b0) _
    _ ≤ _ := by gcongr

/-- An eventual upper bound on a quadratic sequence of cardinalities gives an
upper bound at every sufficiently large cardinality with arbitrarily small loss. -/
theorem upper_from_quadratic_cardinalities (D : ℕ) (hd : 0 < D) (c : ℝ)
    (estimate : ∀ᶠ m : ℕ in atTop, normalizedCoefficient (D*m^2) ≤ c)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, normalizedCoefficient n < c+ε := by
  have loglim : Tendsto (fun t : ℕ => log (t:ℝ)/(t:ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero
    simpa [Function.comp_def] using h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have klim := tendsto_const_div_atTop_nhds_zero_nat (log (D:ℝ)/2+|c+background|)
  have lim : Tendsto (fun m : ℕ => (4/(m:ℝ))*(log (D:ℝ)/2+log (m:ℝ)+|c+background|)) atTop (𝓝 0) := by
    have lim' := ((klim.add loglim).const_mul (4:ℝ)).congr (fun (m : ℕ) => show
      4*((log (D:ℝ)/2+|c+background|)/(m:ℝ)+log (m:ℝ)/(m:ℝ)) = (4/(m:ℝ))*(log (D:ℝ)/2+log (m:ℝ)+|c+background|) by ring)
    simpa only [add_zero,mul_zero] using lim'
  obtain ⟨m₀,stage⟩ := eventually_atTop.mp (estimate.and (lim.eventually_lt_const he))
  filter_upwards [eventually_ge_atTop (max 2 (D*(max 2 m₀)^2))] with n hn
  let m := (n/D).sqrt + 1
  have low : D*(m-1)^2 ≤ n := by
    simpa [m,Nat.mul_comm D] using
      (Nat.mul_le_mul_left D (Nat.sqrt_le' (n/D))).trans (Nat.mul_div_le n D)
  have high : n ≤ D*m^2 := by
    have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' (n/D))
    simpa [Nat.mul_comm D,m] using h.le
  have large : max 2 m₀ ≤ (n/D).sqrt := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hd).mpr
    (by simpa only [Nat.mul_comm D] using (le_max_right 2 (D*(max 2 m₀)^2)).trans hn))
  have h₂ : 2 ≤ n := (le_max_left ..).trans hn
  have hm : 2 ≤ m := by dsimp [m]; omega
  have h₀ : m₀ ≤ m := by dsimp [m]; omega
  exact (delete_between_squares D m n hd hm h₂ low high c (stage m h₀).1).trans_lt
    (by linarith [(stage m h₀).2])

end SphericalLogEnergy.Latitude
