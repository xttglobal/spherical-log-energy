/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EdgeCalibrationIntegrals

noncomputable section
namespace SphericalLogEnergy.Sector
open Real MeasureTheory Finset

/-- Integrals of uⁿ/(3+u²) on the normalized hexagon half edge. -/
def edgeMoment (n : ℕ) := edgeRationalMoment (sqrt 3) 1 n

theorem edgeMoment_zero : edgeMoment 0 = π/(6*sqrt 3) := by
  rw [edgeMoment,edgeRationalMoment_zero (by positivity),one_div,arctan_inv_sqrt_three]
  ring

theorem edgeMoment_step (n : ℕ) : edgeMoment (n+2) = 1/(n+1)-3*edgeMoment n := by
  rw [edgeMoment,edgeRationalMoment_succ_succ (by positivity),sq_sqrt (by norm_num),one_pow]
  rfl

/-- Fixed rational coefficients expressing the even moments in terms of the single angle π/6. -/
def evenMomentCoefficients : ℕ → ℚ × ℚ
  | 0 => (0,1)
  | j+1 =>
    let m := evenMomentCoefficients j
    (1/(2*(j:ℚ)+1)-3*m.1,-3*m.2)

theorem evenMoment_value (j : ℕ) : edgeMoment (2*j) =
    ((evenMomentCoefficients j).1:ℝ)+((evenMomentCoefficients j).2:ℝ)*(π/(6*sqrt 3)) := by
  induction j with
  | zero => simp [evenMomentCoefficients,edgeMoment_zero]
  | succ j ih =>
    rw [show 2*(j+1)=2*j+2 by omega,edgeMoment_step,ih]
    simp only [evenMomentCoefficients,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,
      Rat.cast_one,Rat.cast_ofNat,Rat.cast_neg,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    ring

theorem normalized_singular_square :
    (∫ u in (0:ℝ)..1,(u/(3+u^2))^2) = edgeMoment 0/2-1/8 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => 3+s^2) (2*t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add 3)
  have hc (t : ℝ) : HasDerivAt (fun u : ℝ => u/(3+u^2)) ((3-t^2)/(3+t^2)^2) t := by
    convert (hasDerivAt_id t).div (hd t) (by positivity) using 1
    <;> first | rfl | (simp only [id_eq]; ring)
  have hcont : Continuous (fun t : ℝ => (3-t^2)/(3+t^2)^2) := by
    exact (continuous_const.sub (continuous_id.pow 2)).div ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun t => by positivity)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun t _ => hc t) (hcont.intervalIntegrable ..)
  norm_num at hh
  have hcon : Continuous (fun t : ℝ => 1/(3+t^2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun t => by positivity)
  have he (t : ℝ) : (t/(3+t^2))^2 = (1/(3+t^2)-(3-t^2)/(3+t^2)^2)/2 := by
    field_simp [show 3+t^2 ≠ 0 by positivity]; ring
  rw [intervalIntegral.integral_congr (fun t _ => he t),intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hcon.intervalIntegrable ..) (hcont.intervalIntegrable ..),hh]
  simp [edgeMoment,edgeRationalMoment,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  <;> ring

theorem unit_power_integral (n : ℕ) : (∫ u in (0:ℝ)..1,u^n) = 1/(n+1:ℕ) := by
  rw [integral_pow]
  simp

theorem unit_polynomial_integral {m : ℕ} (c : Fin m → ℝ) (deg : Fin m → ℕ) :
    (∫ u in (0:ℝ)..1,∑ i,c i*u^(deg i)) = ∑ i,c i/(deg i+1:ℕ) := by
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (fun u : ℝ => c i*u^(deg i)) from continuous_const.mul (continuous_id.pow _)).intervalIntegrable ..)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,unit_power_integral]
  ring

theorem unit_even_rational_integral {m : ℕ} (c : Fin m → ℝ) :
    (∫ u in (0:ℝ)..1,(∑ i,c i*u^(2*i.val))/(3+u^2)) = ∑ i,c i*edgeMoment (2*i.val) := by
  have he (t : ℝ) : (∑ i,c i*t^(2*i.val))/(3+t^2) = ∑ i,c i*(t^(2*i.val)/(3+t^2)) := by
    rw [sum_div]; apply sum_congr rfl; intro i _; ring
  have hc (i : Fin m) : Continuous (fun t : ℝ => c i*(t^(2*i.val)/(3+t^2))) :=
    continuous_const.mul ((continuous_id.pow _).div (continuous_const.add (continuous_id.pow 2)) (fun t => by positivity))
  rw [intervalIntegral.integral_congr (fun t _ => he t),
    intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable ..)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul,edgeMoment,edgeRationalMoment,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end SphericalLogEnergy.Sector
