/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VertexCalibration
import HarmonicGradient

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset Metric Set Filter Topology

def vertexTerm (k : ℕ) (r : ℝ) := latticeHarmonic (6*(k+1))*r^(6*(k+1))*(-1:ℝ)^(k+1)

def vertexTermDerivative (k : ℕ) (r : ℝ) :=
  ((6*(k+1):ℕ):ℝ)*latticeHarmonic (6*(k+1))*r^(6*(k+1)-1)*(-1:ℝ)^(k+1)

theorem vertex_term_derivative_bound (k : ℕ) {r : ℝ} (hr : |r| ≤ clipRadius) :
    ‖vertexTermDerivative k r‖ ≤ (26/clipRadius)*(1/27)^(k+1) := by
  have h := harmonic_derivative_bound k (z:=(r:ℂ)) (by simpa using hr)
  have he : complexHarmonicDerivative k (r:ℂ) =
      (((6*(k+1):ℕ):ℝ)*latticeHarmonic (6*(k+1))*r^(6*(k+1)-1):ℝ) := by
    unfold complexHarmonicDerivative
    push_cast
    rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  simpa only [vertexTermDerivative,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one] using h

private theorem term_deriv (k : ℕ) (r : ℝ) :
    HasDerivAt (vertexTerm k) (vertexTermDerivative k r) r := by
  convert (((hasDerivAt_pow (6*(k+1)) r).const_mul (latticeHarmonic (6*(k+1)))).mul_const ((-1:ℝ)^(k+1))) using 1
  <;> first | rfl | (dsimp [vertexTermDerivative]; ring)

private theorem clip_pos : 0 < clipRadius := by unfold clipRadius radiusSq; positivity

theorem vertex_majorant_summable : Summable (fun n : ℕ => (26/clipRadius)*(1/27:ℝ)^(n+1)) :=
  ((summable_nat_add_iff (f:=fun k : ℕ => (1/27:ℝ)^k) 1).mpr
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left _

theorem vertexTermSeries_hasDerivAt {r : ℝ} (hr : |r| < clipRadius) :
    HasDerivAt (fun x => ∑' k,vertexTerm k x) (∑' k,vertexTermDerivative k r) r := by
  apply hasDerivAt_tsum_of_isPreconnected (t:=ball (0:ℝ) clipRadius) (y₀:=0)
    vertex_majorant_summable isOpen_ball (convex_ball (0:ℝ) clipRadius).isPreconnected
    (fun k y _ => term_deriv k y)
  · intro k y hy
    have h : |y| < clipRadius := by simpa [mem_ball_iff_norm] using hy
    exact vertex_term_derivative_bound k h.le
  · exact mem_ball_self clip_pos
  · simpa [vertexTerm] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
  · simpa [mem_ball_iff_norm] using hr

theorem vertexTrace_derivative {r : ℝ} (hr : 0 < r) (hR : r < clipRadius) :
    deriv vertexTrace r+1/r-π*r = ∑' k,vertexTermDerivative k r := by
  have he : vertexTrace =ᶠ[𝓝 r] (fun t => -log t+π*t^2/2+coreShift+∑' k,vertexTerm k t) := by
    filter_upwards [Ioo_mem_nhds hr hR] with t ht
    exact vertexTrace_series ht.1 ht.2.le
  have h := ((((Real.hasDerivAt_log hr.ne').neg).add (((hasDerivAt_pow 2 r).const_mul π).div_const 2)).add_const
    coreShift).add (vertexTermSeries_hasDerivAt (by rwa [abs_of_pos hr]))
  rw [he.deriv_eq]
  have h' := h.deriv
  simp only [Pi.add_def,Pi.neg_def,Pi.mul_def] at h'
  rw [h']
  ring

theorem vertex_derivative_tail {r : ℝ} (hr : |r| ≤ clipRadius) :
    |(∑' k,vertexTermDerivative k r)-∑ k ∈ range 12,vertexTermDerivative k r| ≤ 1.08/10^17 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/27)
    (by norm_num : (1/27:ℝ) < 1)).mul_left ((26/clipRadius)*(1/27:ℝ)^13)
  have hb (j : ℕ) : ‖vertexTermDerivative (j+12) r‖ ≤ ((26/clipRadius)*(1/27:ℝ)^13)*(1/27)^j := by
    simpa only [show j+12+1=13+j by omega,pow_add,mul_assoc] using vertex_term_derivative_bound (j+12) hr
  have hs := Summable.of_norm_bounded vertex_majorant_summable (fun k => vertex_term_derivative_bound k hr)
  apply (((hasSum_nat_add_iff' (f:=fun k => vertexTermDerivative k r) 12).mpr hs.hasSum).norm_le_of_bounded hg hb).trans
  have hl := radius_enclosure.1
  field_simp [clip_pos.ne']
  nlinarith

end SphericalLogEnergy.Sector
