/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PressureNormalization

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset MeasureTheory

def endpointMode (m : ℕ) : ℚ := ∑ j ∈ range (2*m+1),edgeBinomial m j
def meanModeSum := ∑ k ∈ range 12,modeScale k*((modeMean (3*(k+1)):ℝ)-(endpointMode (3*(k+1)):ℝ))
def linearModeSum := ∑ k ∈ range 12,modeScale k*(modeLinear (3*(k+1)):ℝ)
def rationalModeSum := ∑ k ∈ range 12,modeScale k*
  (((modeRational (3*(k+1))).1:ℝ)+((modeRational (3*(k+1))).2:ℝ)*(π/(6*sqrt 3)))
def quadraticModeSum := ∑ i ∈ range 12,∑ j ∈ range 12,
  modeScale i*modeScale j*(modeCross (3*(i+1)) (3*(j+1)):ℝ)

@[local fun_prop] private theorem modeCont (m : ℕ) : Continuous (unitMode m) := by unfold unitMode; fun_prop
@[local fun_prop] private theorem slopeCont (m : ℕ) : Continuous (unitSlope m) := by unfold unitSlope; fun_prop
@[local fun_prop] private theorem polyCont : Continuous pressurePoly := by unfold pressurePoly; fun_prop
@[local fun_prop] private theorem polySlopeCont : Continuous pressureSlopePoly := by unfold pressureSlopePoly; fun_prop

theorem pressurePoly_mean : (∫ u in (0:ℝ)..1,pressurePoly u)-pressurePoly 1 = meanModeSum := by
  have he (m : ℕ) : unitMode m 1 = (endpointMode m:ℝ) := by simp [unitMode,endpointMode]
  unfold pressurePoly meanModeSum
  rw [intervalIntegral.integral_finsetSum (f:=fun k u => modeScale k*unitMode (3*(k+1)) u)
    (fun k _ => (show Continuous (fun u : ℝ => modeScale k*unitMode (3*(k+1)) u) by fun_prop).intervalIntegrable ..)]
  rw [←sum_sub_distrib]
  apply sum_congr rfl; intro k _
  rw [intervalIntegral.integral_const_mul,unitMode_mean,he,mul_sub]

theorem pressureScaled_mean : (∫ u in (0:ℝ)..1,pressureValueScaled u) =
    1-sqrt 3*π/6-π*halfEdge^2/3+meanModeSum := by
  have hlog : (∫ u in (0:ℝ)..1,log (3+u^2)/2) = log 4/2-1+sqrt 3*(π/6) := by
    simpa only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),one_pow,one_mul,show (3:ℝ)+1=4 by norm_num,
      one_div,arctan_inv_sqrt_three] using integral_edge_log (sqrt_pos.mpr (by norm_num : (0:ℝ)<3)) 1
  let L (u : ℝ) := log (3+u^2)/2
  have hden (u : ℝ) : 3+u^2 ≠ 0 := by positivity
  have hL : Continuous L := by unfold L; fun_prop (disch := exact hden)
  have he (u : ℝ) : pressureValueScaled u =
      (-(L u)+log 4/2)+(π*halfEdge^2/2)*(u^2-1)+(pressurePoly u-pressurePoly 1) := by
    dsimp [pressureValueScaled,L]; ring
  have h₁ : Continuous (fun u : ℝ => -(L u)+log 4/2) := hL.neg.add continuous_const
  have h₂ : Continuous (fun u : ℝ => (π*halfEdge^2/2)*(u^2-1)) := by fun_prop
  rw [intervalIntegral.integral_congr (fun u _ => he u)]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add,
    intervalIntegral.integral_sub,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul]
  simp only [L,hlog,intervalIntegral.integral_const,sub_zero,one_smul,unit_power_integral,pressurePoly_mean]
  norm_num
  <;> ring

theorem pressureSlope_linear : (∫ u in (0:ℝ)..1,pressureSlopePoly u*u) = linearModeSum := by
  have he (t : ℝ) : pressureSlopePoly t*t = ∑ k ∈ range 12,modeScale k*(unitSlope (3*(k+1)) t*t) := by
    simp [pressureSlopePoly,sum_mul,mul_assoc]
  rw [intervalIntegral.integral_congr (fun u _ => he u)]
  rw [intervalIntegral.integral_finsetSum (f:=fun k t => modeScale k*(unitSlope (3*(k+1)) t*t))
    (fun k _ => (show Continuous (fun t : ℝ => modeScale k*(unitSlope (3*(k+1)) t*t)) by fun_prop).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul,unitSlope_linear,linearModeSum]

theorem pressureSlope_rational : (∫ u in (0:ℝ)..1,pressureSlopePoly u*u/(3+u^2)) = rationalModeSum := by
  have hden (t : ℝ) : 3+t^2≠0 := by positivity
  have he (t : ℝ) : pressureSlopePoly t*t/(3+t^2) =
      ∑ k ∈ range 12,modeScale k*(unitSlope (3*(k+1)) t*t/(3+t^2)) := by
    simp only [pressureSlopePoly,sum_mul,sum_div]
    apply sum_congr rfl; intro k _; ring
  rw [intervalIntegral.integral_congr (fun u _ => he u)]
  rw [intervalIntegral.integral_finsetSum (f:=fun k t => modeScale k*(unitSlope (3*(k+1)) t*t/(3+t^2)))
    (fun k _ => (show Continuous (fun t : ℝ => modeScale k*(unitSlope (3*(k+1)) t*t/(3+t^2))) by
      fun_prop (disch := exact hden)).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul,unitSlope_rational,rationalModeSum]

theorem pressureSlope_square : (∫ u in (0:ℝ)..1,pressureSlopePoly u^2) = quadraticModeSum := by
  let f (i j : ℕ) (u : ℝ) := (modeScale i*modeScale j)*(unitSlope (3*(i+1)) u*unitSlope (3*(j+1)) u)
  have he (t : ℝ) : pressureSlopePoly t^2 = ∑ i ∈ range 12,∑ j ∈ range 12,f i j t := by
    simp only [pressureSlopePoly,sq,sum_mul,mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    dsimp only [f]; ring
  have hc (i j : ℕ) : Continuous (f i j) := continuous_const.mul ((slopeCont _).mul (slopeCont _))
  rw [intervalIntegral.integral_congr (fun u _ => he u),intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable ..)]
  apply sum_congr rfl; intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable ..)]
  simp only [f,intervalIntegral.integral_const_mul,unitSlope_cross]

def scaledSquareAverage :=
  let c := π*halfEdge^2
  π/(12*sqrt 3)-1/8+c^2/3+2*c*linearModeSum+quadraticModeSum
    -2*c*(1-3*(π/(6*sqrt 3)))-2*rationalModeSum

theorem pressureScaled_square : (∫ u in (0:ℝ)..1,(pressureSlopeScaled u)^2) = scaledSquareAverage := by
  let c := π*halfEdge^2
  have he (u : ℝ) : (pressureSlopeScaled u)^2 =
      (u/(3+u^2))^2+c^2*u^2+(2*c)*(pressureSlopePoly u*u)+(pressureSlopePoly u)^2-
      (2*c)*(u^2/(3+u^2))-2*(pressureSlopePoly u*u/(3+u^2)) := by
    unfold pressureSlopeScaled; dsimp [c]; ring
  have hc (t : ℝ) : 3+t^2≠0 := by positivity
  have hR : (∫ u in (0:ℝ)..1,u^2/(3+u^2)) = 1-3*(π/(6*sqrt 3)) := by
    have h := edgeMoment_step 0
    rw [edgeMoment_zero] at h
    simpa only [edgeMoment,edgeRationalMoment,sq_sqrt (by norm_num : (0:ℝ)≤3),
      Nat.zero_add,Nat.cast_zero,zero_add,div_one] using h
  rw [intervalIntegral.integral_congr (fun u _ => he u)]
  have hs := polySlopeCont
  simp (disch := apply Continuous.intervalIntegrable; fun_prop (disch := exact hc _)) only
    [intervalIntegral.integral_sub,intervalIntegral.integral_add,intervalIntegral.integral_const_mul]
  rw [normalized_singular_square,edgeMoment_zero,unit_power_integral,pressureSlope_linear,
    pressureSlope_square,hR,pressureSlope_rational]
  unfold scaledSquareAverage
  dsimp [c]; push_cast
  ring

theorem finitePressure_formula :
    finitePressure = -2*(1-sqrt 3*π/6-π*halfEdge^2/3+meanModeSum)-
      scaledSquareAverage/(2*π*halfEdge^2) := by
  rw [finitePressure_scaled]
  have he (u : ℝ) : -2*pressureValueScaled u-(pressureSlopeScaled u/halfEdge)^2/(2*π) =
      -2*pressureValueScaled u-(pressureSlopeScaled u)^2/(2*π*halfEdge^2) := by ring
  have hs := polySlopeCont
  have hp := polyCont
  have hden (u : ℝ) : 3+u^2 ≠ 0 := by positivity
  have h₁ : Continuous pressureValueScaled := by
    unfold pressureValueScaled
    fun_prop (disch := exact hden)
  have h₂ : Continuous pressureSlopeScaled := by
    unfold pressureSlopeScaled
    fun_prop (disch := exact hden)
  rw [intervalIntegral.integral_congr (fun u _ => he u)]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div,pressureScaled_mean,pressureScaled_square]

end SphericalLogEnergy.Sector
