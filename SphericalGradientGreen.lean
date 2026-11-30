/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalMeridianPairing
import SphericalMeridianGeometry
import SphericalPoleRenormalization

noncomputable section
open MeasureTheory Set Filter Real Complex
open scoped Topology NNReal InnerProductSpace
namespace SphericalLogEnergy

def meridianUnit (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + Real.sin θ * I

theorem norm_meridianUnit (θ : ℝ) : ‖meridianUnit θ‖ = 1 := by simp [meridianUnit]

theorem poleGradient_measurable (p : Point) : Measurable (poleGradient p) := by
  unfold poleGradient
  fun_prop

theorem poleGradient_norm_le (p y : Point) : ‖poleGradient p y‖ ≤ (dist y p)⁻¹ := by
  by_cases h : y=p
  · subst y; simp [poleGradient]
  have hs := poleGradient_norm_sq h
  apply (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr dist_nonneg)).mp
  rw [hs,inv_pow]
  linarith

private theorem ray_lip {u : ℂ} (hu : ‖u‖=1) : LipschitzWith 1 (fun r : ℝ => r • u) := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  rw [dist_eq_norm,dist_eq_norm,← sub_smul,norm_smul,hu]; simp

/-- The stereographic expression for a meridian differential. A measurable
tangential gradient represents the derivative of the trial along almost every
radial arc, in each site-centered chart. -/
def HasMeridianGradient (f : Point → ℝ) (G : Point → Space) : Prop :=
  ∀ x : Point, ∀ᵐ θ ∂volume.restrict (Ioo (-π) π),
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      HasDerivAt (fun t => f (meridianPoint x (meridianUnit θ) t))
        ⟪meridianVelocity x (meridianUnit θ) r, G (meridianPoint x (meridianUnit θ) r)⟫_ℝ r

private theorem integrate_meridians (p : Point) {k : Point → ℝ} (hk : Measurable k)
    {C : ℝ} (hbound : ∀ r : ℝ, 0<r → ∀ θ : ℝ,
      ‖r*chartAreaDensity (r • meridianUnit θ)*k (meridianPoint p (meridianUnit θ) r)‖ ≤ C*(1+r^2)⁻¹) :
    (∫ y, k y ∂sphereArea p) =
      ∫ θ in Ioo (-π) π, ∫ r in Ioi (0:ℝ),
        r*chartAreaDensity (r • meridianUnit θ)*k (meridianPoint p (meridianUnit θ) r) := by
  let U := Ioi (0:ℝ)
  let V := Ioo (-π) π
  let A (t : ℝ × ℝ) := t.1 * chartAreaDensity (t.1 • meridianUnit t.2) *
    k (meridianPoint p (meridianUnit t.2) t.1)
  have hunit : Continuous meridianUnit := by unfold meridianUnit; fun_prop
  have hrad : Continuous (fun t : ℝ × ℝ => t.1 • meridianUnit t.2) :=
    continuous_fst.smul (hunit.comp continuous_snd)
  have hA : Measurable A :=
    (measurable_fst.mul (chartAreaDensity_continuous.comp hrad).measurable).mul
      (hk.comp ((oppositeChart_lipschitz p).continuous.comp hrad).measurable)
  haveI : IsFiniteMeasure (volume.restrict V) := by
    apply isFiniteMeasure_restrict.mpr
    exact (measure_Ioo_lt_top ..).ne
  have hj : Integrable A ((volume.restrict U).prod (volume.restrict V)) := by
    apply ((integrable_inv_one_add_sq.const_mul C).integrableOn.comp_fst (volume.restrict V)).mono' hA.aestronglyMeasurable
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with t ht
    exact hbound t.1 ht.1 t.2
  rw [opposite_integral_sphereArea p hk,← Complex.integral_comp_polarCoord_symm]
  have he (t : ℝ × ℝ) : Complex.polarCoord.symm t = t.1 • meridianUnit t.2 := by
    simp [Complex.polarCoord_symm_apply,meridianUnit,Complex.real_smul,mul_add]
  simp_rw [he,smul_eq_mul,← mul_assoc]
  change (∫ t in U ×ˢ V, A t) = _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  exact integral_prod_symm _ hj

/-- First variation of the physical logarithmic kernel, for a bounded
measurable tangential gradient and a Lipschitz trial. -/
theorem poleGradient_pairing (p x : Point) {f : Point → ℝ} {G : Point → Space} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hm : Measurable G) (hB : ∃ B : ℝ, ∀ y, ‖G y‖ ≤ B)
    (hG : HasMeridianGradient f G) :
    (∫ y, ⟪poleGradient x y,G y⟫_ℝ ∂sphereArea p) = 2*π*f x - (∫ y, f y ∂sphereArea p)/2 := by
  rw [sphereArea_eq p x]
  obtain ⟨B,hB⟩ := hB
  obtain ⟨M,hM⟩ := (isCompact_range hf.continuous.norm).bddAbove
  have hM' (y : Point) : ‖f y‖ ≤ M := hM (mem_range_self y)
  let k (y : Point) := ⟪poleGradient x y,G y⟫_ℝ + f y/2
  have hmI : Measurable (fun y => ⟪poleGradient x y,G y⟫_ℝ) :=
    continuous_inner.measurable.comp ((poleGradient_measurable x).prodMk hm)
  have measK : Measurable k := hmI.add (hf.continuous.measurable.div_const 2)
  have hrad (r : ℝ) (hr : 0<r) (θ : ℝ) :
      ‖r*chartAreaDensity (r • meridianUnit θ)*k (meridianPoint x (meridianUnit θ) r)‖ ≤
        (B+M)*2*(1+r^2)⁻¹ := by
    let y := meridianPoint x (meridianUnit θ) r
    have hd : dist y x = 2*r/√(1+r^2) := by
      calc dist y x = dist (chartPoint x (r • meridianUnit θ)) (chartPoint x 0) := by
             simpa only [y,meridianPoint,oppositeChart_zero] using oppositeChart_dist x (r • meridianUnit θ) 0
           _ = _ := by rw [chartPoint_dist]; simp [chartScale,norm_meridianUnit,abs_of_pos hr]; ring
    have hden : chartAreaDensity (r • meridianUnit θ) = (2/(1+r^2))^2 := by simp [chartAreaDensity,norm_meridianUnit,abs_of_pos hr]
    have hρ : 0 ≤ r*(2/(1+r^2))^2 := by positivity
    have hw : ‖k y‖ ≤ (dist y x)⁻¹*B+M/2 := by
      apply (norm_add_le _ _).trans
      apply add_le_add
      · exact (abs_real_inner_le_norm ..).trans (mul_le_mul (poleGradient_norm_le ..) (hB y) (norm_nonneg _) (inv_nonneg.mpr dist_nonneg))
      · simpa using div_le_div_of_nonneg_right (hM' y) (show (0:ℝ) ≤ 2 by norm_num)
    rw [norm_mul,hden,Real.norm_eq_abs,abs_of_nonneg hρ]
    apply (mul_le_mul_of_nonneg_left hw hρ).trans
    rw [hd]
    have h1 : 1 ≤ √(1+r^2) := le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
    have h2 := Real.sq_sqrt (show 0 ≤ 1+r^2 by positivity)
    have b0 := (norm_nonneg (G x)).trans (hB x)
    have m0 := (norm_nonneg (f x)).trans (hM' x)
    have le1 : √(1+r^2) ≤ 1+r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sqrt_nonneg (1+r^2))]
    have le2 : r ≤ 1+r^2 := by nlinarith [sq_nonneg (r-1)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right le1 b0,mul_le_mul_of_nonneg_right le2 m0]
  have he := integrate_meridians x measK hrad
  have ang : ∀ᵐ θ ∂volume.restrict (Ioo (-π) π),
      (∫ r in Ioi (0:ℝ), r*chartAreaDensity (r • meridianUnit θ)*k (meridianPoint x (meridianUnit θ) r)) = f x := by
    filter_upwards [hG x] with θ hθ
    let u := meridianUnit θ
    let F (r : ℝ) := f (meridianPoint x u r)
    have hu : ‖u‖=1 := norm_meridianUnit θ
    have hl : LipschitzWith _ F := hf.comp ((oppositeChart_lipschitz x).comp (ray_lip hu))
    have h1 := radial_lipschitz_green hl ⟨M,fun r => hM' _⟩
    have h2 : IntegrableOn (fun r : ℝ => -(1+r^2)⁻¹ * deriv F r) (Ioi 0) :=
      (integrable_inv_one_add_sq.neg.mul_bdd (measurable_deriv _).aestronglyMeasurable
        (.of_forall fun r => norm_deriv_le_of_lipschitz hl)).integrableOn
    have h3 : IntegrableOn (fun r : ℝ => (2*r/(1+r^2)^2)*F r) (Ioi 0) := by
      have crc : Continuous (fun r : ℝ => 2*r/(1+r^2)^2) :=
        (continuous_const.mul continuous_id).div ((continuous_const.add (continuous_id.pow 2)).pow 2)
          (fun r => (show (1+r^2)^2 ≠ 0 by positivity))
      have hc : Continuous (fun r : ℝ => (2*r/(1+r^2)^2)*F r) := crc.mul hl.continuous
      apply ((integrable_inv_one_add_sq.const_mul M).integrableOn).mono' hc.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by dsimp [Ioi] at hr; positivity : 0 ≤ 2*r/(1+r^2)^2)]
      apply (mul_le_mul_of_nonneg_left (hM' _) (by dsimp [Ioi] at hr; positivity : 0 ≤ 2*r/(1+r^2)^2)).trans
      have hm0 := (norm_nonneg (f x)).trans (hM' x)
      have hd : 2*r ≤ 1+r^2 := by nlinarith [sq_nonneg (r-1)]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hd hm0]
    have hg (r : ℝ) (hr : 0<r) : r*chartAreaDensity (r • u)*⟪poleGradient x (meridianPoint x u r),G (meridianPoint x u r)⟫_ℝ =
        -(1+r^2)⁻¹ * ⟪meridianVelocity x u r,G (meridianPoint x u r)⟫_ℝ := by
      rw [← real_inner_smul_left,meridian_gradient_flux x hu hr,real_inner_smul_left]
    calc
      _ = ∫ r in Ioi (0:ℝ), -(1+r^2)⁻¹*deriv F r+(2*r/(1+r^2)^2)*F r := by
        apply integral_congr_ae
        filter_upwards [hθ,ae_restrict_mem measurableSet_Ioi] with r hd hr
        change r*chartAreaDensity (r • u)*k (meridianPoint x u r) = _
        rw [show k (meridianPoint x u r) = _ from rfl,mul_add,hg r hr,show deriv F r = _ from hd.deriv]
        have hr' : 0 < r := hr
        simp only [chartAreaDensity,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos hr']
        dsimp only [F,u]; field_simp
      _ = _ := by rw [integral_add h2 h3,h1,sub_add_cancel]; simp [F,meridianPoint]
  rw [integral_congr_ae ang,setIntegral_const] at he
  have len : (volume : Measure ℝ).real (Ioo (-π) π) = 2*π := by
    rw [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith [pi_pos])]; ring
  rw [len,smul_eq_mul] at he
  have hi : Integrable (fun y => ⟪poleGradient x y,G y⟫_ℝ) (sphereArea x) := by
    apply ((spherical_reciprocal_integrable x x).mul_const B).mono' hmI.aestronglyMeasurable
    exact .of_forall fun y => (abs_real_inner_le_norm ..).trans
      (mul_le_mul (poleGradient_norm_le ..) (hB y) (norm_nonneg _) (inv_nonneg.mpr dist_nonneg))
  have hj : Integrable f (sphereArea x) := (integrable_const M).mono' hf.continuous.aestronglyMeasurable (.of_forall hM')
  change (∫ y, ⟪poleGradient x y,G y⟫_ℝ + f y/2 ∂sphereArea x) = _ at he
  rw [integral_add hi (hj.div_const 2),integral_div] at he
  linarith

end SphericalLogEnergy
