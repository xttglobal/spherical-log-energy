/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CalibrationArithmetic
import EtaSeriesTail

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Triangular

theorem RationalBall.weaken {a b : RationalBall} {x : ℝ} (hx : a.mem x)
    (h : |a.center-b.center|+a.error ≤ b.error) : b.mem x := by
  unfold RationalBall.mem at hx
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hh
  apply (abs_sub_le x (a.center:ℝ) (b.center:ℝ)).trans
  linarith only [hx,hh]

private def piQuarterLog := (⟨-24156447527049044469103689/10^26,1/10^25⟩ : RationalBall)

private theorem piQuarterLog_mem : piQuarterLog.mem (log (π/4)) := by
  have H (q : ℚ) (hq : |1-q/4| < 1) :
      (RationalBall.logOneSub (1-q/4) 50).mem (log ((q:ℝ)/4)) := by
    have h := RationalBall.logOneSub_mem hq 50
    simpa using h
  have lo := (abs_le.mp (H piLo (by decide +kernel))).1
  have hi := (abs_le.mp (H piHi (by decide +kernel))).2
  have he : piQuarterLog.center-piQuarterLog.error ≤
      (RationalBall.logOneSub (1-piLo/4) 50).center-(RationalBall.logOneSub (1-piLo/4) 50).error ∧
      (RationalBall.logOneSub (1-piHi/4) 50).center+(RationalBall.logOneSub (1-piHi/4) 50).error ≤
        piQuarterLog.center+piQuarterLog.error := by decide +kernel
  have he₁ := (Rat.cast_le (K:=ℝ)).mpr he.1
  have he₂ := (Rat.cast_le (K:=ℝ)).mpr he.2
  push_cast at he₁ he₂
  have hl := log_le_log (by norm_num [piLo] : 0 < (piLo:ℝ)/4) (div_le_div_of_nonneg_right pi_interval.1 (by norm_num))
  have hu := log_le_log (by positivity : 0 < π/4) (div_le_div_of_nonneg_right pi_interval.2 (by norm_num))
  apply abs_le.mpr
  constructor <;> linarith only [he₁,he₂,lo,hi,hl,hu]

private def scaleLogBall : RationalBall := ⟨176595654829640025170085472/10^26,1/10^24⟩

private theorem scaleLogBall_mem : scaleLogBall.mem (log (2*π/spacing)) := by
  have h := RationalBall.add_mem (RationalBall.add_mem piQuarterLog_mem
    (RationalBall.mul_mem (RationalBall.point_mem (-3)) (RationalBall.logOneSub_mem (by norm_num : |(1/2:ℚ)|<1) 95)))
    (RationalBall.mul_mem (RationalBall.point_mem (1/4)) (RationalBall.logOneSub_mem (by norm_num : |(1/4:ℚ)|<1) 55))
  have hh := RationalBall.weaken (b:=scaleLogBall) h (by decide +kernel)
  convert hh using 1
  push_cast
  rw [spacing,Real.log_div (by positivity) (by positivity),Real.log_sqrt (by positivity),
    log_div (by norm_num) (by positivity),Real.log_sqrt (by norm_num),log_mul (by norm_num) pi_pos.ne',
    log_div pi_pos.ne' (by norm_num),show (1-1/2:ℝ)=2⁻¹ by norm_num,log_inv,
    show (1-1/4:ℝ)=3/4 by norm_num,log_div (by norm_num) (by norm_num),
    show (4:ℝ) = 2^2 by norm_num,log_pow]
  ring

private def logFactorBall (j : ℕ) : RationalBall :=
  (RationalBall.sum (range 12) (fun k => ((nomeBall.pow (j+1)).pow (k+1)).mul
    (.point (1/(k+1:ℕ))))).neg

private theorem logFactorBall_mem (j : ℕ) : (logFactorBall j).mem (logPartial (nome^(j+1)) 12) := by
  apply RationalBall.neg_mem
  apply RationalBall.sum_mem
  intro k _
  have h := RationalBall.mul_mem (RationalBall.pow_mem (RationalBall.pow_mem nome_mem (j+1)) (k+1))
    (RationalBall.point_mem (1/(k+1:ℕ)))
  simpa [div_eq_mul_inv] using h

private def finiteLogEtaBall : RationalBall := ⟨-22241955993418116835549276/10^26,1/10^25⟩

private theorem finiteLogEtaBall_mem : finiteLogEtaBall.mem etaLogFinite := by
  have h := RationalBall.add_mem (RationalBall.mul_mem
    (RationalBall.mul_mem (RationalBall.between_mem pi_interval) (RationalBall.between_mem sqrt3_interval))
    (RationalBall.point_mem (-1/24))) (RationalBall.sum_mem (s:=range 12) (fun j _ => logFactorBall_mem j))
  have hh := RationalBall.weaken (b:=finiteLogEtaBall) h (by decide +kernel)
  convert hh using 1
  dsimp [etaLogFinite]
  push_cast
  ring

def etaConstantBall : RationalBall := ⟨-132111742842803791498986919/10^26,2/10^24⟩

theorem etaConstantBall_mem : etaConstantBall.mem etaConstant := by
  have he : (⟨0,1/10^28⟩ : RationalBall).mem (log ‖ModularForm.eta tau‖-etaLogFinite) := by
    simpa [RationalBall.mem] using etaLogFinite_error
  have h := RationalBall.add_mem (RationalBall.neg_mem scaleLogBall_mem)
    (RationalBall.mul_mem (RationalBall.point_mem (-2)) (RationalBall.add_mem finiteLogEtaBall_mem he))
  have hh := RationalBall.weaken (b:=etaConstantBall) h (by decide +kernel)
  convert hh using 1
  dsimp [etaConstant]
  push_cast
  ring

end SphericalLogEnergy.Sector
