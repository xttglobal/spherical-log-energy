/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteriorModeProfiles
import EdgeErrorDerivative

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Set

def traceCorrection (s : ℂ) := edgeLogError (radiusSq:ℝ)-edgeLogError s
def deltaCorrection (L A : ℂ) (u : ℝ) := traceCorrection (L^2)-tailValue L A u
def angularCorrection (L A T : ℂ) (u : ℝ) :=
  (-2*L^2*deriv edgeLogError (L^2)-tailRadial L A u 1-2*deltaCorrection L A u)*T-tailAngular L A u 1

private theorem radius_error_bound : ‖edgeLogError (radiusSq:ℝ)‖≤23/10^21 := by
  have hb := radiusSq_bounds
  have hi := geometric_constants_enclosed.2.1
  norm_num [Archive.Endpoints.contains,Archive.d2Bounds] at hi
  apply edgeLogError_bound <;> simp only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hb.1] : 0≤radiusSq)]
  · linarith [hb.1]
  · linarith [hb.2]
  · apply abs_le.mpr; constructor <;> linarith [hb.1,hb.2,hi.1,hi.2]

theorem omitted_corrections {L A T : ℂ} {u : ℝ} (hl : 0.27≤‖L‖) (hu : ‖L‖≤0.631)
    (hs : ‖L^2-((inradius^2:ℝ):ℂ)‖ ≤ 0.225) (hA : ‖A‖≤2.2) (hT : ‖T‖≤2.3) :
    ‖traceCorrection (L^2)‖ ≤ 46/10^21 ∧ ‖deltaCorrection L A u‖≤4/10^18 ∧
      ‖angularCorrection L A T u‖≤75/10^17 := by
  have hℓ := (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hl
  have hᵤ := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hu
  have hE := edgeLogError_bound (s:=L^2) (by rw [norm_pow]; linarith) (by rw [norm_pow]; linarith) (hs.trans (by norm_num))
  have he : ‖traceCorrection (L^2)‖≤46/10^21 := (norm_sub_le ..).trans (by linarith only [radius_error_bound,hE])
  obtain ⟨hD,hR,hY⟩ := tail_profiles hu hA u (x:=1) (by simp)
  rw [mul_one] at hR hY
  have hδ : ‖deltaCorrection L A u‖≤4/10^18 := (norm_sub_le ..).trans (by linarith only [he,hD])
  have hK := edgeLogError_derivative hl (hu.trans (by norm_num)) hs
  have hd : ‖-2*L^2*deriv edgeLogError (L^2)‖≤5/10^18 := by
    rw [norm_mul,norm_mul,norm_pow]; norm_num
    nlinarith only [mul_le_mul hᵤ hK (norm_nonneg _) (by norm_num)]
  let a := -2*L^2*deriv edgeLogError (L^2)
  let b := tailRadial L A u 1
  let c := 2*deltaCorrection L A u
  have hc : ‖c‖≤8/10^18 := by dsimp [c]; rw [norm_mul]; norm_num; linarith only [hδ]
  have h : ‖a-b-c‖≤299/10^18 := by
    linarith only [norm_sub_le a b,norm_sub_le (a-b) c,hd,hR,hc]
  refine ⟨he,hδ,?_⟩
  change ‖(a-b-c)*T-tailAngular L A u 1‖ ≤ _
  apply (norm_sub_le ..).trans
  rw [norm_mul]; linarith only [mul_le_mul h hT (norm_nonneg _) (by norm_num),hY]

end SphericalLogEnergy.Sector
