/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

noncomputable section

namespace SphericalLogEnergy.Gauss
open Complex

def phaseScale : ℤ := 2^120
theorem phaseScale_pos : 0 < phaseScale := by decide +kernel

structure GridComplex where
  x : ℤ
  y : ℤ
  deriving Inhabited

def GridComplex.value (u : GridComplex) : ℂ :=
  ⟨(u.x:ℝ)/phaseScale, (u.y:ℝ)/phaseScale⟩

def GridComplex.mul (u v : GridComplex) : GridComplex :=
  ⟨(u.x*v.x-u.y*v.y)/phaseScale, (u.x*v.y+u.y*v.x)/phaseScale⟩

def GridComplex.squareSteps (u : GridComplex) : ℕ → GridComplex
  | 0 => u
  | n+1 => let v := u.squareSteps n; v.mul v

def GridComplex.powers (u : GridComplex) : ℕ → GridComplex
  | 0 => ⟨phaseScale, 0⟩
  | k+1 => (u.powers k).mul u

private theorem grid_round_error (m : ℤ) :
    |(m:ℝ)/(phaseScale:ℝ)^2-((m/phaseScale:ℤ):ℝ)/phaseScale| ≤ 1/(phaseScale:ℝ) := by
  have hd : (0:ℝ) < phaseScale := by exact_mod_cast phaseScale_pos
  have h₁ : ((m/phaseScale:ℤ):ℝ)*phaseScale ≤ m := by
    exact_mod_cast Int.ediv_mul_le m phaseScale_pos.ne'
  have h₂ : (m:ℝ) < (((m/phaseScale:ℤ):ℝ)+1)*phaseScale := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self m phaseScale_pos
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

theorem GridComplex.mul_error (u v : GridComplex) :
    ‖u.value*v.value-(u.mul v).value‖ ≤ 2/(phaseScale:ℝ) := by
  apply (norm_le_abs_re_add_abs_im _).trans
  have hx := grid_round_error (u.x*v.x-u.y*v.y)
  have hy := grid_round_error (u.x*v.y+u.y*v.x)
  push_cast at hx hy
  simp only [value, GridComplex.mul, Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im]
  have ex : (u.x:ℝ)/phaseScale*(v.x/phaseScale) - u.y/phaseScale*(v.y/phaseScale) =
      (u.x*v.x-u.y*v.y)/(phaseScale:ℝ)^2 := by ring
  have ey : (u.x:ℝ)/phaseScale*(v.y/phaseScale) + u.y/phaseScale*(v.x/phaseScale) =
      (u.x*v.y+u.y*v.x)/(phaseScale:ℝ)^2 := by ring
  rw [ex,ey]
  exact (add_le_add hx hy).trans_eq (by ring)

theorem product_phase_error {z w a b c : ℂ} {e f r : ℝ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (he : ‖z-a‖ ≤ e) (hf : ‖w-b‖ ≤ f)
    (hf₁ : f ≤ 1) (hr : ‖a*b-c‖ ≤ r) : ‖z*w-c‖ ≤ 2*e+f+r := by
  have hb : ‖b‖ ≤ 2 := by
    have hh := norm_add_le (b-w) w
    rw [sub_add_cancel, norm_sub_rev, hw] at hh
    linarith
  have hprod : ‖z*w-a*b‖ ≤ 2*e+f := by
    rw [show z*w-a*b = (z-a)*b + z*(w-b) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,hz,one_mul]
    linarith only [mul_le_mul he hb (norm_nonneg _) (by linarith [norm_nonneg (z-a)] : 0 ≤ e), hf]
  have ht := dist_triangle (z*w) (a*b) c
  simp only [dist_eq_norm] at ht
  linarith

end SphericalLogEnergy.Gauss
