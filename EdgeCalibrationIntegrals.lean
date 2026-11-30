/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatticeSector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace SphericalLogEnergy.Sector
open Real MeasureTheory Polynomial

private theorem den_pos {d : ℝ} (hd : 0 < d) (t : ℝ) : 0 < d^2+t^2 := by positivity

private theorem den_derivative (d t : ℝ) :
    HasDerivAt (fun s : ℝ => d^2+s^2) (2*t) t := by
  simpa [Pi.add_def] using ((hasDerivAt_pow 2 t).const_add (d^2))

private theorem angle_derivative {d : ℝ} (hd : 0 < d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => arctan (s/d)) (d/(d^2+t^2)) t := by
  convert (Real.hasDerivAt_arctan (t/d)).comp t ((hasDerivAt_id t).div_const d) using 1
  <;> first | rfl | (field_simp [hd.ne',(den_pos hd t).ne'] <;> ring)

theorem integral_edge_log {d : ℝ} (hd : 0 < d) (T : ℝ) :
    (∫ t in (0:ℝ)..T,log (d^2+t^2)/2) = T*log (d^2+T^2)/2-T+d*arctan (T/d) := by
  let F (t : ℝ) := t*log (d^2+t^2)/2-t+d*arctan (t/d)
  have hf (t : ℝ) : HasDerivAt F (log (d^2+t^2)/2) t := by
    have hlog := (den_derivative d t).log (den_pos hd t).ne'
    convert ((((hasDerivAt_id t).mul hlog).div_const 2).sub (hasDerivAt_id t)).add
      ((angle_derivative hd t).const_mul d) using 1
    <;> first | rfl | (simp only [id_eq]; field_simp [(den_pos hd t).ne'] <;> ring)
  have hc : Continuous (fun t : ℝ => log (d^2+t^2)/2) :=
    ((continuous_const.add (continuous_id.pow 2)).log (fun t => (den_pos hd t).ne')).div_const 2
  simpa [F] using intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T) (fun t _ => hf t) (hc.intervalIntegrable ..)

def edgeRationalMoment (d T : ℝ) (j : ℕ) := ∫ t in (0:ℝ)..T,t^j/(d^2+t^2)

theorem edgeRationalMoment_zero {d : ℝ} (hd : 0 < d) (T : ℝ) :
    edgeRationalMoment d T 0 = arctan (T/d)/d := by
  have hf (t : ℝ) : HasDerivAt (fun s : ℝ => arctan (s/d)/d) (1/(d^2+t^2)) t := by
    convert (angle_derivative hd t).div_const d using 1 <;> first | rfl | field_simp
  have hc : Continuous (fun t : ℝ => 1/(d^2+t^2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun t => (den_pos hd t).ne')
  simpa [edgeRationalMoment] using intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T)
    (fun t _ => hf t) (hc.intervalIntegrable ..)

theorem edgeRationalMoment_one {d : ℝ} (hd : 0 < d) (T : ℝ) :
    edgeRationalMoment d T 1 = (log (d^2+T^2)-log (d^2))/2 := by
  have hf (t : ℝ) : HasDerivAt (fun s : ℝ => log (d^2+s^2)/2) (t/(d^2+t^2)) t := by
    convert ((den_derivative d t).log (den_pos hd t).ne').div_const 2 using 1
    <;> first | rfl | ring
  have hc := continuous_id.div (continuous_const.add (continuous_id.pow 2)) (fun t => (den_pos hd t).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=T) (fun t _ => hf t) (hc.intervalIntegrable ..)
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero] at h
  simpa [edgeRationalMoment,sub_div] using h

theorem edgeRationalMoment_succ_succ {d : ℝ} (hd : 0 < d) (T : ℝ) (j : ℕ) :
    edgeRationalMoment d T (j+2) = T^(j+1)/(j+1)-d^2*edgeRationalMoment d T j := by
  have he (t : ℝ) : t^(j+2)/(d^2+t^2) = t^j-d^2*(t^j/(d^2+t^2)) := by
    rw [pow_add]; field_simp [(den_pos hd t).ne']; ring
  have hc : Continuous (fun t : ℝ => d^2*(t^j/(d^2+t^2))) :=
    continuous_const.mul ((continuous_id.pow j).div (continuous_const.add (continuous_id.pow 2))
      (fun t => (den_pos hd t).ne'))
  simp only [edgeRationalMoment]
  rw [intervalIntegral.integral_congr (fun t _ => he t),intervalIntegral.integral_sub
    ((show Continuous (fun t : ℝ => t^j) from continuous_id.pow j).intervalIntegrable ..) (hc.intervalIntegrable ..),integral_pow,intervalIntegral.integral_const_mul]
  simp

/-- The real and imaginary parts of a power on a vertical edge are polynomials in the height. -/
def edgePower (d : ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1,0)
  | n+1 =>
    let p := edgePower d n
    (C d*p.1-X*p.2,X*p.1+C d*p.2)

theorem edgePower_eval (d t : ℝ) (n : ℕ) :
    ((edgePower d n).1.eval t,(edgePower d n).2.eval t) =
      ((⟨d,t⟩^n:ℂ).re,(⟨d,t⟩^n:ℂ).im) := by
  induction n with
  | zero => simp [edgePower]
  | succ n ih =>
    have hre := congrArg Prod.fst ih
    have him := congrArg Prod.snd ih
    dsimp only at hre him
    simp only [edgePower,eval_sub,eval_add,eval_mul,eval_C,eval_X,hre,him,pow_succ,Complex.mul_re,Complex.mul_im]
    congr 1 <;> ring

end SphericalLogEnergy.Sector
