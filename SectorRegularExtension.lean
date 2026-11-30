/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedTrialProfiles
import ClippedSectorIntervals
import SphericalPolarGradient

noncomputable section
open Set Real Metric Filter MeasureTheory
open scoped Topology NNReal
namespace SphericalLogEnergy.Sector

private theorem clip_pos : 0<clipRadius := by unfold clipRadius radiusSq; positivity

private theorem facetUnit_lipschitz {a : ℂ} (ha : a≠0) : LipschitzWith 1 (facetUnit a) := by
  have h (θ : ℝ) := (meridianUnit_hasDerivAt θ).const_mul (‖a‖⁻¹ • a)
  apply lipschitzWith_of_nnnorm_deriv_le (fun θ => (h θ).differentiableAt)
  intro θ
  rw [(h θ).deriv]
  exact_mod_cast (show ‖(‖a‖⁻¹ • a)*(Complex.I*meridianUnit θ)‖≤1 by
    simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖a‖⁻¹),norm_ne_zero_iff.mpr ha,norm_meridianUnit])

def extendedRegular (P : ℝ × ℂ → ℝ) (a : ℂ) (r θ : ℝ) := coreShift+r*P (r,facetUnit a θ)-π*r^2/2

/-- A single globally Lipschitz extension of the reduced profile represents
the exact regular field on the whole closed radial-angular rectangle. -/
theorem actual_regular_extension {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {a : ℂ} (ha : a ∈ S)
    (hne : (facetParameters (↑S) clipRadius a).Nonempty) :
    ∃ (K : ℝ≥0) (P : ℝ × ℂ → ℝ), LipschitzWith K P ∧
      ∀ r ∈ Icc 0 clipRadius, ∀ θ ∈ Icc (facetLower (↑S) clipRadius a) (facetUpper (↑S) clipRadius a),
        trialRegular (‖a‖/2) (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a) r θ =
          extendedRegular P a r θ := by
  let m := facetMid (↑S) clipRadius a
  let w := facetWidth (↑S) clipRadius a
  obtain ⟨K,hK⟩ := facetProfile_lipschitz S hn ha m w
  obtain ⟨P,hP,hag⟩ := hK.extend_real
  refine ⟨K,P,hP,?_⟩
  intro r hr θ hθ
  obtain ⟨hu,_,hang⟩ := facet_angular_interval hn clip_pos ha hne hθ
  have he := facetProfile_value hn ha hu hr
  rw [clippedTrialRay_on_facet hn clip_pos hu.1 (Finset.mem_filter.mpr ⟨ha,hu.2⟩),facetTrial,hang,trial,singularRadial] at he
  have hmatch := hag (show (r,facetUnit a θ) ∈ Icc 0 clipRadius ×ˢ facetDirections S clipRadius a from ⟨hr,hu⟩)
  change facetProfile a m w (r,facetUnit a θ)=P (r,facetUnit a θ) at hmatch
  change _=coreShift+r*facetProfile a m w (r,facetUnit a θ) at he
  rw [hmatch] at he
  dsimp only [extendedRegular,m,w] at *
  linarith

private theorem joint_partials_measurable (f : ℝ → ℝ → ℝ) (h : Continuous f.uncurry) :
    Measurable (fun z : ℝ × ℝ => deriv (f z.1) z.2) ∧
    Measurable (fun z : ℝ × ℝ => deriv (fun r => f r z.2) z.1) := by
  let g (θ r : ℝ) := f r θ
  have hg : Continuous g.uncurry := h.comp continuous_swap
  have hm := measurable_deriv_with_param (f := g) hg
  exact ⟨measurable_deriv_with_param h,hm.comp (measurable_swap (α := ℝ) (β := ℝ))⟩

theorem extendedRegular_measurable_partials {a : ℂ} (ha : a≠0) {P : ℝ × ℂ → ℝ} {K : ℝ≥0} (hp : LipschitzWith K P) :
    Measurable (fun z : ℝ × ℝ => deriv (fun θ => extendedRegular P a z.1 θ) z.2) ∧
    Measurable (fun z : ℝ × ℝ => deriv (fun r => extendedRegular P a r z.2) z.1) := by
  apply joint_partials_measurable (extendedRegular P a)
  have hc := (facetUnit_lipschitz ha).continuous
  exact (continuous_const.add (continuous_fst.mul (hp.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))))).sub ((continuous_const.mul (continuous_fst.pow 2)).div_const 2)

/-- The angular derivative is O(r) uniformly down to the apex. Its apparent
polar factor 1/r therefore introduces no singular regular Dirichlet energy. -/
theorem extendedRegular_angular_bound {a : ℂ} (ha : a≠0) {P : ℝ × ℂ → ℝ} {K : ℝ≥0}
    (hp : LipschitzWith K P) (r θ : ℝ) :
    ‖deriv (fun t => extendedRegular P a r t) θ‖ ≤ |r| * K := by
  have hv : LipschitzWith 1 (fun t => (r,facetUnit a t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro t t'; simpa [Prod.dist_eq,dist_nonneg] using (facetUnit_lipschitz ha).dist_le_mul t t'
  have hpr : LipschitzWith K (fun t => P (r,facetUnit a t)) := by simpa only [mul_one,Function.comp_apply,Function.comp_def] using hp.comp hv
  let B := ‖r‖₊*K
  have h : LipschitzWith B (extendedRegular P a r) := by
    apply LipschitzWith.of_dist_le_mul
    intro t t'
    have hh := hpr.dist_le_mul t t'
    rw [Real.dist_eq] at hh
    rw [Real.dist_eq,show extendedRegular P a r t-extendedRegular P a r t'=r*(P (r,facetUnit a t)-P (r,facetUnit a t')) by unfold extendedRegular; ring,abs_mul]
    dsimp only [B,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg r)]
  exact norm_deriv_le_of_lipschitz h

end SphericalLogEnergy.Sector
