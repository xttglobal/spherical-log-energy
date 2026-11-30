/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HarmonicSeriesTail
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
open Real Set Filter Finset
open scoped Topology
namespace SphericalLogEnergy.Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

def harmonicAngleBound (w : ℝ) := 1+2*(6*w/π)^2

private theorem harmonicAngle_bound (u w : ℝ) (k : ℕ) :
    |(-1:ℝ)^(k+1)+(6*w/π)^2*(cos ((k+1:ℕ)*π*u)-(-1:ℝ)^(k+1))| ≤ harmonicAngleBound w := by
  have h := abs_sub_le (cos ((k+1:ℕ)*π*u)) 0 ((-1:ℝ)^(k+1))
  simp only [sub_zero,zero_sub,abs_neg,abs_pow,abs_neg,abs_one,one_pow] at h
  apply (abs_add_le _ _).trans
  rw [abs_pow,abs_neg,abs_one,one_pow,abs_mul,abs_of_nonneg (sq_nonneg _)]
  unfold harmonicAngleBound
  have h₂ : |cos ((k+1:ℕ)*π*u)-(-1:ℝ)^(k+1)| ≤ 2 := by linarith [abs_cos_le_one (((k+1:ℕ):ℝ)*π*u)]
  linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (6*w/π))]

private theorem harmonicTerm_bound_at_clip (k : ℕ) (u w : ℝ) :
    |harmonicTerm clipRadius u w k| ≤ (26*harmonicAngleBound w)*(1/27)^(k+1) := by
  let n := 6*(k+1)
  have hn : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by dsimp [n]; omega)
  have h := weighted_harmonic_bound k clip_pos.le le_rfl
  change |(n:ℝ)*latticeHarmonic n*clipRadius^n| ≤ 26*(1/27)^(k+1) at h
  rw [mul_assoc,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ))] at h
  have hh := (le_mul_of_one_le_left (abs_nonneg (latticeHarmonic n*clipRadius^n)) hn).trans h
  rw [harmonicTerm,abs_mul]
  apply (mul_le_mul hh (harmonicAngle_bound u w k) (abs_nonneg _) (by positivity)).trans_eq
  ring

private theorem harmonicTerm_radial_bound {r : ℝ} (hr : r ∈ Icc 0 clipRadius) (u w : ℝ) (k : ℕ) :
    |harmonicTerm r u w k| ≤ (r/clipRadius)*((26*harmonicAngleBound w)*(1/27)^(k+1)) := by
  let n := 6*(k+1)
  have hratio : 0 ≤ r/clipRadius := div_nonneg hr.1 clip_pos.le
  have hsmall : r/clipRadius ≤ 1 := (div_le_one clip_pos).mpr hr.2
  have hp : (r/clipRadius)^n ≤ r/clipRadius := pow_le_of_le_one hratio hsmall (by dsimp [n]; omega)
  have he : harmonicTerm r u w k = (r/clipRadius)^n*harmonicTerm clipRadius u w k := by
    have he : r^n = (r/clipRadius)^n*clipRadius^n := by rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ clip_pos.ne')]
    unfold harmonicTerm
    change latticeHarmonic n*r^n*_ = (r/clipRadius)^n * (latticeHarmonic n*clipRadius^n*_ )
    rw [he]; ring
  rw [he,abs_mul,abs_of_nonneg (pow_nonneg hratio _)]
  exact mul_le_mul hp (harmonicTerm_bound_at_clip k u w) (abs_nonneg _) hratio

private theorem harmonic_series_majorant (w : ℝ) :
    HasSum (fun k : ℕ => (26*harmonicAngleBound w)*(1/27)^(k+1)) (harmonicAngleBound w) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/27) (by norm_num : (1/27:ℝ)<1)).mul_left (26*harmonicAngleBound w*(1/27))
  rw [show 26*harmonicAngleBound w*(1/27)*(1-1/27)⁻¹ = harmonicAngleBound w by ring] at h
  apply h.congr_fun
  intro k
  rw [pow_succ]; ring

/-- Uniform over the angular variable, including sectors of arbitrarily small width.
In particular all approaching straight sectors have the same pole shift. -/
theorem harmonics_apex_bound {r : ℝ} (hr : r ∈ Icc 0 clipRadius) (u w : ℝ) :
    |harmonics r u w| ≤ (r/clipRadius)*harmonicAngleBound w := by
  have h := (harmonic_series_majorant w).mul_left (r/clipRadius)
  have hh (k : ℕ) : ‖harmonicTerm r u w k‖ ≤ (r/clipRadius)*((26*harmonicAngleBound w)*(1/27)^(k+1)) := harmonicTerm_radial_bound hr u w k
  exact (Summable.of_norm_bounded h.summable hh).hasSum.norm_le_of_bounded h hh

theorem harmonics_continuousOn (w : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => harmonics p.1 p.2 w) {p | p.1 ∈ Icc 0 clipRadius} := by
  apply continuousOn_tsum (u := fun k : ℕ => (26*harmonicAngleBound w)*(1/27)^(k+1))
  · intro i
    apply Continuous.continuousOn
    fun_prop
  · exact (harmonic_series_majorant w).summable
  · rintro k ⟨r,u⟩ hr
    exact (harmonicTerm_radial_bound hr u w k).trans (mul_le_of_le_one_left (by unfold harmonicAngleBound; positivity) ((div_le_one clip_pos).mpr hr.2))

end SphericalLogEnergy.Sector
