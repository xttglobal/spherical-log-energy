/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EdgeHarmonicExpansion

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Filter Topology

private theorem clip_pos : 0 < clipRadius := by unfold clipRadius radiusSq; positivity

private theorem geometric (a : ℝ) :
    HasSum (fun k : ℕ => (26*a)*(1/27:ℝ)^(k+1)) a := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/27) (by norm_num : (1/27:ℝ)<1)).mul_left ((26*a)/27)
  rw [show 26*a/27*(1-1/27:ℝ)⁻¹=a by ring] at h
  exact h.congr_fun (fun k => by rw [pow_succ]; ring)

theorem harmonicField_norm {z : ℂ} (hz : ‖z‖ ≤ clipRadius) : ‖harmonicField z‖ ≤ 1/6 := by
  apply (complexHarmonic_summable hz).hasSum.norm_le_of_bounded (geometric (1/6))
  intro k
  let n := 6*(k+1)
  have h := weighted_harmonic_bound k (norm_nonneg z) hz
  change |((n:ℝ)*latticeHarmonic n)*‖z‖^n| ≤ _ at h
  rw [mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at h
  have hn : (6:ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by dsimp [n]; omega)
  have hh := (mul_le_mul_of_nonneg_right hn (mul_nonneg (abs_nonneg (latticeHarmonic n)) (pow_nonneg (norm_nonneg z) n))).trans h
  simp only [complexHarmonicTerm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  change |latticeHarmonic n| *‖z‖^n ≤ _
  linarith

def harmonicSlope (z : ℂ) := ∑' k,complexHarmonicDerivative k z

theorem harmonicSlope_norm {z : ℂ} (hz : ‖z‖ ≤ clipRadius) : ‖harmonicSlope z‖ ≤ 1/clipRadius := by
  have h := geometric (1/clipRadius)
  simp only [← div_eq_mul_one_div (26:ℝ)] at h
  exact (Summable.of_norm_bounded h.summable (fun k => harmonic_derivative_bound k hz)).hasSum.norm_le_of_bounded h
    (fun k => harmonic_derivative_bound k hz)

def polarPoint (r t : ℝ) := (r:ℂ)*Complex.exp ((t:ℂ)*Complex.I)

theorem polarPoint_norm (r t : ℝ) : ‖polarPoint r t‖ = |r| := by
  simp [polarPoint,norm_mul,Complex.norm_exp,Complex.mul_re]

theorem polar_field {r : ℝ} (hr : |r| ≤ clipRadius) (t : ℝ) :
    (harmonicField (polarPoint r t)).re = ∑' k : ℕ,
      latticeHarmonic (6*(k+1))*r^(6*(k+1))*cos ((6*(k+1):ℕ)*t) := by
  rw [harmonicField,Complex.re_tsum (complexHarmonic_summable (by simpa [polarPoint_norm] using hr))]
  apply tsum_congr
  intro k
  let n := 6*(k+1)
  have hp : (polarPoint r t)^n = (r^n:ℝ)*Complex.exp (((n:ℝ)*t:ℝ)*Complex.I) := by
    unfold polarPoint
    rw [mul_pow,← Complex.exp_nat_mul]; push_cast; ring_nf
  change ((latticeHarmonic n:ℂ)*(polarPoint r t)^n).re = _
  rw [hp,← mul_assoc,← Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.exp_re]
  simp [Complex.mul_re,Complex.mul_im,n]

/-- The full angular series is a linear combination of the same holomorphic field on two rays. -/
theorem harmonics_polar {r : ℝ} (hr : |r| ≤ clipRadius) (u w : ℝ) :
    harmonics r u w = (1-(6*w/π)^2)*(harmonicField (polarPoint r (π/6))).re+
      (6*w/π)^2*(harmonicField (polarPoint r (π*u/6))).re := by
  let term (k : ℕ) (t : ℝ) := (complexHarmonicTerm k (polarPoint r t)).re
  have hs (t : ℝ) : Summable (fun k => term k t) :=
    Complex.reCLM.summable (complexHarmonic_summable (by simpa only [polarPoint_norm] using hr))
  have hA (t : ℝ) (k : ℕ) : term k t =
      latticeHarmonic (6*(k+1))*r^(6*(k+1))*cos ((6*(k+1):ℕ)*t) := by
    let n := 6*(k+1)
    have hp : (polarPoint r t)^n = (r^n:ℝ)*Complex.exp (((n:ℝ)*t:ℝ)*Complex.I) := by
      unfold polarPoint; rw [mul_pow,← Complex.exp_nat_mul]; push_cast; ring_nf
    change ((latticeHarmonic n:ℂ)*(polarPoint r t)^n).re = _
    rw [hp,← mul_assoc,← Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.exp_re]
    simp [Complex.mul_re,Complex.mul_im,n]
  have hf (t : ℝ) : (harmonicField (polarPoint r t)).re = ∑' k,term k t :=
    Complex.re_tsum (complexHarmonic_summable (by simpa only [polarPoint_norm] using hr))
  rw [hf,hf,← tsum_mul_left,← tsum_mul_left,← ((hs _).mul_left _).tsum_add ((hs _).mul_left _)]
  apply tsum_congr
  intro k
  rw [hA,hA]
  have e (t : ℝ) : ((6*(k+1):ℕ):ℝ)*(π*t/6) = ((k+1:ℕ):ℝ)*π*t := by push_cast; ring
  have e' : ((6*(k+1):ℕ):ℝ)*(π/6) = ((k+1:ℕ):ℝ)*π := by push_cast; ring
  rw [e,e',cos_nat_mul_pi]
  ring

theorem harmonic_width {d m w : ℝ} (ha : Admissible d m w) :
    0 ≤ 6*w/π ∧ 6*w/π ≤ 2.2 := by
  exact ⟨div_nonneg (by linarith [ha.width]) pi_pos.le,(div_le_iff₀ pi_pos).mpr
    (by linarith [ha.angle_bound,ha.midpoint,pi_gt_d2])⟩

theorem harmonics_value_bound {d m w r : ℝ} (ha : Admissible d m w) (hr : |r| ≤ clipRadius) (u : ℝ) :
    |harmonics r u w| ≤ 11/6 := by
  rw [harmonics_polar hr]
  have hv (t : ℝ) : |(harmonicField (polarPoint r t)).re| ≤ 1/6 :=
    (Complex.abs_re_le_norm _).trans (harmonicField_norm (by rwa [polarPoint_norm]))
  have hw := harmonic_width ha
  have hsq : (6*w/π)^2 ≤ 5 := by nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]
  have hab : |1-(6*w/π)^2| ≤ 6 := abs_le.mpr ⟨by linarith,by nlinarith only [sq_nonneg (6*w/π)]⟩
  apply (abs_add_le ..).trans
  simp only [abs_mul,abs_of_nonneg (sq_nonneg (6*w/π))]
  linarith only [mul_le_mul hab (hv (π/6)) (abs_nonneg _) (by norm_num),
    mul_le_mul hsq (hv (π*u/6)) (abs_nonneg _) (by norm_num)]

private theorem polar_deriv {r t : ℝ → ℝ} {x dr dt : ℝ} (hr : HasDerivAt r dr x) (ht : HasDerivAt t dt x) :
    HasDerivAt (fun y => polarPoint (r y) (t y))
      ((dr:ℂ)*Complex.exp ((t x:ℂ)*Complex.I)+(polarPoint (r x) (t x))*((dt:ℂ)*Complex.I)) x := by
  have h₁ := (Complex.hasDerivAt_exp _).comp x (ht.ofReal_comp.mul_const Complex.I)
  apply (hr.ofReal_comp.mul h₁).congr_deriv
  dsimp [polarPoint]; ring

theorem polar_slope {r t : ℝ → ℝ} {x dr dt : ℝ} (hr : HasDerivAt r dr x) (ht : HasDerivAt t dt x)
    (hx : |r x| < clipRadius) :
    ∃ v, HasDerivAt (fun y => (harmonicField (polarPoint (r y) (t y))).re) v x ∧
      |v| ≤ (1/clipRadius)*(|dr|+|r x| *|dt|) := by
  let z := polarPoint (r x) (t x)
  let v := (dr:ℂ)*Complex.exp ((t x:ℂ)*Complex.I)+z*((dt:ℂ)*Complex.I)
  have hfield : HasDerivAt harmonicField (harmonicSlope z) z :=
    complexHarmonic_hasDerivAt (by rwa [polarPoint_norm])
  have hc := hfield.comp x (polar_deriv hr ht)
  refine ⟨(harmonicSlope z*v).re,?_,?_⟩
  · simpa [Function.comp_def,v,z,mul_comm] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc
  · apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    apply mul_le_mul (harmonicSlope_norm (by simpa only [z,polarPoint_norm] using hx.le)) _ (norm_nonneg _) (by positivity [clip_pos])
    apply (norm_add_le ..).trans
    simp [z,polarPoint_norm,norm_mul,Complex.norm_exp,Complex.mul_re]

end SphericalLogEnergy.Sector
