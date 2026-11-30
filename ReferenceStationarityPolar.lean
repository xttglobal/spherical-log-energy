/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityField

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Real Triangular Set Filter Topology

def direction (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*Complex.I)
def polarSlope (r θ : ℝ) := deriv harmonicField (polarPoint r θ) * direction θ
def reField (r θ : ℝ) := (harmonicField (polarPoint r θ)).re
def imField (r θ : ℝ) := (harmonicField (polarPoint r θ)).im
def qSlope (r : ℝ) := -1/r+π*r

theorem direction_parts (θ : ℝ) : (direction θ).re = cos θ ∧ (direction θ).im = sin θ := by
  simp [direction,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im]

theorem polarPoint_derivative {r θ : ℝ → ℝ} {t dr dθ : ℝ}
    (hr : HasDerivAt r dr t) (ht : HasDerivAt θ dθ t) :
    HasDerivAt (fun v => polarPoint (r v) (θ v)) (direction (θ t)*((dr:ℂ)+(r t:ℂ)*(dθ:ℂ)*Complex.I)) t := by
  have e := (Complex.hasDerivAt_exp _).comp t (ht.ofReal_comp.mul_const Complex.I)
  apply (hr.ofReal_comp.mul e).congr_deriv
  dsimp only [direction,Function.comp_def]; ring

theorem field_derivative {r θ : ℝ → ℝ} {t dr dθ : ℝ} (hr : HasDerivAt r dr t)
    (ht : HasDerivAt θ dθ t) (small : |r t|<spacing) :
    HasDerivAt (fun v => harmonicField (polarPoint (r v) (θ v)))
      (polarSlope (r t) (θ t)*((dr:ℂ)+(r t:ℂ)*(dθ:ℂ)*Complex.I)) t := by
  have f := (stationarity_field_analytic (by simpa only [polarPoint_norm] using small : ‖polarPoint (r t) (θ t)‖ < spacing)).differentiableAt.hasDerivAt
  have e := f.comp t (polarPoint_derivative hr ht)
  apply e.congr_deriv
  dsimp only [polarSlope]; ring

theorem polar_re_derivative {r θ : ℝ → ℝ} {t dr dθ : ℝ} (hr : HasDerivAt r dr t)
    (ht : HasDerivAt θ dθ t) (small : |r t|<spacing) :
    HasDerivAt (fun v => reField (r v) (θ v))
      (dr*(polarSlope (r t) (θ t)).re-r t*dθ*(polarSlope (r t) (θ t)).im) t := by
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (field_derivative hr ht small)).congr_deriv
  simp only [Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem polar_im_derivative {r θ : ℝ → ℝ} {t dr dθ : ℝ} (hr : HasDerivAt r dr t)
    (ht : HasDerivAt θ dθ t) (small : |r t|<spacing) :
    HasDerivAt (fun v => imField (r v) (θ v))
      (dr*(polarSlope (r t) (θ t)).im+r t*dθ*(polarSlope (r t) (θ t)).re) t := by
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (field_derivative hr ht small)).congr_deriv
  simp only [Complex.imCLM_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem imField_ray {r θ : ℝ} (hr : |r|<spacing) (ray : θ = π/6 ∨ θ = -(π/6)) :
    imField r θ = 0 := by
  rw [imField,harmonicField,Complex.im_tsum (stationarity_series_summable (by rwa [polarPoint_norm]))]
  suffices H : ∀ k, (complexHarmonicTerm k (polarPoint r θ)).im = 0 by simp only [H,tsum_zero]
  intro k
  let n := 6*(k+1)
  have hp : (polarPoint r θ)^n = (r^n:ℝ)*Complex.exp (((n:ℝ)*θ:ℝ)*Complex.I) := by
    unfold polarPoint
    rw [mul_pow,←Complex.exp_nat_mul]; push_cast; ring_nf
  change (((latticeHarmonic n:ℝ):ℂ)*(polarPoint r θ)^n).im = 0
  rw [hp,←mul_assoc,←Complex.ofReal_mul,Complex.im_ofReal_mul,Complex.exp_im]
  have s : sin ((n:ℝ)*θ) = 0 := by
    rcases ray with rfl|rfl
    · rw [show (n:ℝ)*(π/6) = ((k+1:ℕ):ℝ)*π by dsimp [n]; push_cast; ring,Real.sin_nat_mul_pi]
    · rw [mul_neg,sin_neg,show (n:ℝ)*(π/6) = ((k+1:ℕ):ℝ)*π by dsimp [n]; push_cast; ring,Real.sin_nat_mul_pi,neg_zero]
  simp [Complex.mul_im,s]

theorem ray_normal {r θ : ℝ} (hr : |r|<spacing) (ray : θ = π/6 ∨ θ = -(π/6)) :
    (polarSlope r θ).im = 0 := by
  have same : (fun v => imField v θ) =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt (g:=fun _ => spacing) continuousAt_const hr] with v hv
    exact imField_ray hv ray
  have hd := polar_im_derivative (hasDerivAt_id r) (hasDerivAt_const r θ) hr
  simpa using hd.deriv.symm.trans (same.deriv_eq.trans (deriv_const r 0))

theorem radial_q_deriv {r : ℝ} (hr : r ≠ 0) : HasDerivAt singularRadial (qSlope r) r := by
  apply ((hasDerivAt_log hr).neg.add (((hasDerivAt_pow 2 r).const_mul π).div_const 2)).congr_deriv
  dsimp [qSlope]; ring

theorem vertex_slope {r : ℝ} (hr : 0<r) (hs : r<spacing) :
    deriv vertexTrace r = qSlope r+(polarSlope r (π/6)).re := by
  have eq : vertexTrace =ᶠ[𝓝 r] (fun v => singularRadial v+coreShift+reField v (π/6)) := by
    filter_upwards [Ioo_mem_nhds hr hs] with v hv
    have h := stationarity_potential_series (z:=polarPoint v (π/6))
      (by rw [polarPoint_norm,abs_of_pos hv.1]; exact hv.2)
      (norm_pos_iff.mp (by rw [polarPoint_norm,abs_of_pos hv.1]; exact hv.1))
    change thetaPotential (polarPoint v (π/6))-vertexValue = _
    rw [h,polarPoint_norm,abs_of_pos hv.1]
    dsimp only [coreShift,singularRadial,reField]; ring
  have hd := polar_re_derivative (hasDerivAt_id r) (hasDerivAt_const r (π/6)) (by simpa [abs_of_pos hr] using hs)
  rw [eq.deriv_eq]
  simpa only [Pi.add_def,id_eq,one_mul,zero_mul,mul_zero,sub_zero] using (((radial_q_deriv hr.ne').add_const coreShift).add hd).deriv

end SphericalLogEnergy.Sector.Stationarity
