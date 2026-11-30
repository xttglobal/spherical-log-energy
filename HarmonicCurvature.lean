/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolarHarmonicBounds

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set Metric

def curvatureTerm (k : ℕ) (z : ℂ) :=
  let n := 6*(k+1)
  (n:ℂ)*(latticeHarmonic n:ℂ)*((n-1:ℕ):ℂ)*z^(n-2)

private theorem clip_pos : 0<clipRadius := by linarith [radius_enclosure.1]

private theorem majorant (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ clipRadius) :
    ‖curvatureTerm k z‖ ≤ (156/(27*clipRadius^2))*(2/27:ℝ)^k := by
  let n := 6*(k+1)
  have hn : 2 ≤ n := by dsimp [n]; omega
  have h := weighted_harmonic_bound k clip_pos.le le_rfl
  change |((n:ℝ)*latticeHarmonic n)*clipRadius^n| ≤ _ at h
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (pow_nonneg clip_pos.le _)] at h
  have hh : ‖z‖^(n-2)*clipRadius^2 ≤ clipRadius^n := by
    rw [← show clipRadius^(n-2+2)=clipRadius^n by rw [Nat.sub_add_cancel hn],pow_add]
    gcongr
  have hk : k+1 ≤ 2^k := k.lt_two_pow_self
  have hn' : ((n-1:ℕ):ℝ) ≤ 6*2^k := by exact_mod_cast (show n-1 ≤ 6*2^k by dsimp [n]; omega)
  have hA : (n:ℝ)*|latticeHarmonic n| *(‖z‖^(n-2)*clipRadius^2) ≤ 26*(1/27:ℝ)^(k+1) :=
    (mul_le_mul_of_nonneg_left hh (by positivity)).trans h
  have hB := mul_le_mul hA hn' (Nat.cast_nonneg _) (by positivity)
  change ‖((n:ℂ)*(latticeHarmonic n:ℂ))*((n-1:ℕ):ℂ)*z^(n-2)‖ ≤ _
  rw [norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  rw [show (156/(27*clipRadius^2))*(2/27:ℝ)^k=(156/27*(2/27)^k)/clipRadius^2 by ring,
    le_div_iff₀ (sq_pos_of_pos clip_pos)]
  calc
    _ = ((n:ℝ)*|latticeHarmonic n| *(‖z‖^(n-2)*clipRadius^2))*((n-1:ℕ):ℝ) := by ring
    _ ≤ (26*(1/27:ℝ)^(k+1))*(6*2^k) := hB
    _ = _ := by rw [show (2/27:ℝ)=2*(1/27) by ring,mul_pow,pow_succ]; ring

private def curvatureBound := 156/(27*clipRadius^2)*(1-(2/27:ℝ))⁻¹

private theorem sum_bound : HasSum (fun k : ℕ => (156/(27*clipRadius^2))*(2/27:ℝ)^k) curvatureBound :=
  (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private theorem curvature_bound : curvatureBound ≤ 17 := by
  unfold curvatureBound
  rw [show (1-(2/27:ℝ))⁻¹=27/25 by norm_num]
  rw [show 156/(27*clipRadius^2)*(27/25)=156/(25*clipRadius^2) by ring,
    div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos clip_pos))]
  nlinarith [radiusSq_bounds.1,clipRadius_sq]

theorem harmonicSlope_derivative {z : ℂ} (hz : ‖z‖ < clipRadius) :
    HasDerivAt harmonicSlope (∑' k,curvatureTerm k z) z := by
  apply hasDerivAt_tsum_of_isPreconnected (t:=ball (0:ℂ) clipRadius) (y₀:=0)
    sum_bound.summable isOpen_ball (convex_ball (0:ℂ) clipRadius).isPreconnected
  · intro k y _
    let n := 6*(k+1)
    have he : n-1-1=n-2 := by omega
    convert (hasDerivAt_pow (n-1) y).const_mul ((n:ℂ)*(latticeHarmonic n:ℂ)) using 1
    <;> first | rfl | (dsimp only [curvatureTerm]; rw [he]; ring)
  · intro k y hy
    exact majorant k ((show ‖y‖<clipRadius by simpa [mem_ball_iff_norm] using hy).le)
  · exact mem_ball_self clip_pos
  · have he (k : ℕ) : complexHarmonicDerivative k 0 = 0 := by
      unfold complexHarmonicDerivative
      simp [zero_pow (show 6*(k+1)-1 ≠ 0 by omega)]
    simp only [he,summable_zero]
  · simpa only [mem_ball_iff_norm,sub_zero] using hz

theorem harmonicSlope_lipschitz {z w : ℂ} (hz : ‖z‖ < clipRadius) (hw : ‖w‖ < clipRadius) :
    ‖harmonicSlope z-harmonicSlope w‖ ≤ 17*‖z-w‖ := by
  let B := ball (0:ℂ) clipRadius
  have hb {v : ℂ} (hv : v ∈ B) : ‖v‖<clipRadius := by simpa [B,mem_ball_iff_norm] using hv
  have hd (v : ℂ) (hv : v ∈ B) := harmonicSlope_derivative (hb hv)
  apply (convex_ball (0:ℂ) clipRadius).norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ)
    (fun v hv => (hd v hv).differentiableAt) _ (by simpa [B,mem_ball_iff_norm] using hw)
    (by simpa [B,mem_ball_iff_norm] using hz)
  intro v hv
  rw [(hd v hv).deriv]
  exact ((Summable.of_norm_bounded sum_bound.summable (fun k => majorant k (hb hv).le)).hasSum.norm_le_of_bounded
    sum_bound (fun k => majorant k (hb hv).le)).trans curvature_bound

end SphericalLogEnergy.Sector
