/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HarmonicSeriesTail
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset

def complexHarmonicTerm (k : ℕ) (z : ℂ) :=
  (latticeHarmonic (6*(k+1)):ℂ)*z^(6*(k+1))

def complexHarmonicDerivative (k : ℕ) (z : ℂ) :=
  ((6*(k+1):ℕ):ℂ)*(latticeHarmonic (6*(k+1)):ℂ)*z^(6*(k+1)-1)

private theorem clip_pos : 0 < clipRadius := by unfold clipRadius radiusSq; positivity

theorem harmonic_derivative_bound (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ clipRadius) :
    ‖complexHarmonicDerivative k z‖ ≤ (26/clipRadius)*(1/27)^(k+1) := by
  let n := 6*(k+1)
  have h := weighted_harmonic_bound k clip_pos.le le_rfl
  change |((n:ℝ)*latticeHarmonic n)*clipRadius^n| ≤ _ at h
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (pow_nonneg clip_pos.le n)] at h
  rw [show (26/clipRadius)*(1/27:ℝ)^(k+1) = 26*(1/27)^(k+1)/clipRadius by ring]
  apply (le_div_iff₀ clip_pos).mpr
  change ‖((n:ℂ)*(latticeHarmonic n:ℂ))*z^(n-1)‖*clipRadius ≤ _
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ ((n:ℝ)*|latticeHarmonic n|)*clipRadius^(n-1)*clipRadius := by gcongr <;> exact clip_pos.le
    _ = ((n:ℝ)*|latticeHarmonic n|)*clipRadius^n := by
      rw [mul_assoc,← pow_succ,show n-1+1=n by dsimp [n]; omega]
    _ ≤ _ := h

private theorem deriv_term (k : ℕ) (z : ℂ) :
    HasDerivAt (complexHarmonicTerm k) (complexHarmonicDerivative k z) z := by
  convert ((hasDerivAt_pow (6*(k+1)) z).const_mul (latticeHarmonic (6*(k+1)):ℂ)) using 1
  <;> first | rfl | (dsimp [complexHarmonicDerivative]; ring)

theorem complexHarmonic_hasDerivAt {z : ℂ} (hz : ‖z‖ < clipRadius) :
    HasDerivAt (fun w => ∑' k,complexHarmonicTerm k w) (∑' k,complexHarmonicDerivative k z) z := by
  have hg := (summable_nat_add_iff (f:=fun k : ℕ => (1/27:ℝ)^k) 1).mpr
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  apply hasDerivAt_tsum_of_isPreconnected (t:=Metric.ball (0:ℂ) clipRadius) (y₀:=0)
    (hg.mul_left (26/clipRadius)) Metric.isOpen_ball (convex_ball (0:ℂ) clipRadius).isPreconnected
    (fun k y _ => deriv_term k y)
  · intro k y hy
    have hy' : ‖y‖ < clipRadius := by simpa [mem_ball_iff_norm] using hy
    exact harmonic_derivative_bound k hy'.le
  · exact Metric.mem_ball_self clip_pos
  · simpa [complexHarmonicTerm] using (summable_zero : Summable (fun _ : ℕ => (0:ℂ)))
  · simpa [mem_ball_iff_norm] using hz

/-- The absolute error of the twelve-term complex derivative at any point in the closed
clipping disk. This controls tangential and radial derivatives simultaneously. -/
theorem complexHarmonic_derivative_tail {z : ℂ} (hz : ‖z‖ ≤ clipRadius) :
    ‖(∑' k,complexHarmonicDerivative k z)-∑ k ∈ range 12,complexHarmonicDerivative k z‖ ≤
      1.08/10^17 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/27)
    (by norm_num : (1/27:ℝ) < 1)).mul_left ((26/clipRadius)*(1/27:ℝ)^13)
  have hb (j : ℕ) : ‖complexHarmonicDerivative (j+12) z‖ ≤
      ((26/clipRadius)*(1/27:ℝ)^13)*(1/27)^j := by
    simpa only [show j+12+1=13+j by omega,pow_add,mul_assoc] using harmonic_derivative_bound (j+12) hz
  have hs := (summable_nat_add_iff (f:=fun k => complexHarmonicDerivative k z) 12).mp
    (Summable.of_norm_bounded hg.summable hb)
  apply (((hasSum_nat_add_iff' (f:=fun k => complexHarmonicDerivative k z) 12).mpr hs.hasSum).norm_le_of_bounded hg hb).trans
  have hl := radius_enclosure.1
  field_simp [clip_pos.ne']
  nlinarith

end SphericalLogEnergy.Sector
