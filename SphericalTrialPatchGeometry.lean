/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedConeLipschitz
import SphericalPlacedPole

noncomputable section
open Set Metric Real Finset Filter
open scoped Topology InnerProductSpace
namespace SphericalLogEnergy

/-- A direction patch closed at every apex, including directions that may
be supplied by different active constraints. -/
def radialCone (A : Set ℂ) (R : ℝ) := {z : ℂ | ‖z‖≤R ∧ (z=0 ∨ flatDirection z ∈ A)}

theorem radialCone_closed {A : Set ℂ} (ha : IsClosed A) (R : ℝ) : IsClosed (radialCone A R) := by
  have hc : IsClosed {z : ℂ | z=0 ∨ flatDirection z ∈ A} := by
    rw [←isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hn : z ≠ 0 := fun h => hz (Or.inl h)
    have hdir : flatDirection z ∉ A := fun h => hz (Or.inr h)
    have hcont : ContinuousAt flatDirection z := (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hn)).smul continuousAt_id
    filter_upwards [eventually_ne_nhds hn,hcont.tendsto.eventually (ha.isOpen_compl.mem_nhds hdir)] with w hne hw
    rintro (h|h)
    · exact hne h
    · exact hw h
  exact (isClosed_le continuous_norm continuous_const).inter hc

def poleScaleCorrection (ρ : ℝ) (x y : Point) :=
  -log ρ+log (1-‖centeredCoord x y‖^2)-log (chartScale (centeredCoord x y))

theorem spherical_smooth_restriction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set Point}
    (hs : IsCompact s) (g : Space → F) (hg : ∀ y ∈ s, ContDiffAt ℝ 1 g (y:Space)) :
    HasLipschitzBoundOn (fun y : Point => g y) s := by
  have h := HasLipschitzBoundOn.smooth (hs.image continuous_subtype_val) (f := g) (by
    rintro _ ⟨y,hy,rfl⟩; exact hg y hy)
  exact h.comp ⟨1,(LipschitzWith.subtype_val Point).lipschitzOnWith⟩ (fun y hy => ⟨y,hy,rfl⟩)

private theorem coord_smooth_on_clip {x y : Point} {ρ R : ℝ} (hy : y ∈ sphericalClip x ρ R) :
    ContDiffAt ℝ 1 (coordinateExtension (-x)) (y:Space) := by
  have hc : 0<siteCosine x y := (one_div_pos.mpr (show 0<gnomonicFactor ρ R by unfold gnomonicFactor; positivity)).trans_le hy
  rw [siteCosine_eq_inner,real_inner_comm] at hc
  apply (coordinateExtension_smooth (-x) _).of_le (by norm_num)
  rw [coe_neg_sphere,inner_neg_left]
  linarith

theorem flatCoordinate_lipschitz (x : Point) (ρ R : ℝ) :
    HasLipschitzBoundOn (flatCoordinate ρ x) (sphericalClip x ρ R) := by
  apply spherical_smooth_restriction (sphericalClip_closed x ρ R).isCompact
    (fun v => gnomonic ρ (coordinateExtension (-x) v))
  intro y hy
  let z := centeredCoord x y
  have hz : ‖z‖<1 := (clip_coords hy).2
  have hden : 1-‖z‖^2 ≠ 0 := ne_of_gt (by nlinarith [mul_pos (sub_pos.mpr hz) (by positivity : 0<1+‖z‖)])
  have hc : ContDiffAt ℝ 1 (gnomonic ρ) z := by
    exact (show ContDiffAt ℝ 1 (fun w : ℂ => 2*ρ/(1-‖w‖^2)) z from
      contDiffAt_const.div (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt) hden).smul contDiffAt_id
  exact hc.comp (y:Space) (coord_smooth_on_clip hy)

theorem poleScaleCorrection_lipschitz (x : Point) (ρ R : ℝ) :
    HasLipschitzBoundOn (poleScaleCorrection ρ x) (sphericalClip x ρ R) := by
  let g (z : ℂ) := -log ρ+log (1-‖z‖^2)-log (chartScale z)
  apply spherical_smooth_restriction (sphericalClip_closed x ρ R).isCompact
    (fun v => g (coordinateExtension (-x) v))
  intro y hy
  let z := centeredCoord x y
  have hz : ‖z‖<1 := (clip_coords hy).2
  have hden : 1-‖z‖^2 ≠ 0 := ne_of_gt (by nlinarith [mul_pos (sub_pos.mpr hz) (by positivity : 0<1+‖z‖)])
  have hc : ContDiffAt ℝ 1 g z := by
    have hs : ContDiffAt ℝ 1 chartScale z := (contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt).sqrt (by positivity)
    exact (contDiffAt_const.add ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).log hden)).sub (hs.log (chartScale_pos z).ne')
  exact hc.comp (y:Space) (coord_smooth_on_clip hy)

theorem regularPotential_lipschitz_on_cell {N : ℕ} {X : Configuration N} (hi : Function.Injective X) (i : Fin N) :
    HasLipschitzBoundOn (regularPotential X i) (voronoiCell X i) := by
  apply spherical_smooth_restriction (voronoiCell_closed X i).isCompact
    (fun v => ∑ j ∈ univ.erase i,-log ‖v-(X j:Space)‖)
  intro y hy
  apply ContDiffAt.sum
  intro j hj
  have hne : (y:Space)-(X j:Space) ≠ 0 := by
    intro h
    have he : y = X j := Subtype.ext (sub_eq_zero.mp h)
    have hd := hy j
    rw [he,dist_self] at hd
    exact (ne_of_mem_erase hj) (hi (dist_le_zero.mp hd))
  exact (((contDiffAt_id.sub contDiffAt_const).norm ℝ hne).log (norm_ne_zero_iff.mpr hne)).neg

theorem siteRadius_on_clip_boundary (x y : Point) {ρ R : ℝ} (hρ : 0<ρ) (hR : 0<R)
    (h : siteCosine x y = 1/gnomonicFactor ρ R) : siteRadius ρ x y = R := by
  have ht : 0<gnomonicFactor ρ R := by unfold gnomonicFactor; positivity
  have hs : (gnomonicFactor ρ R)^2 = 1+R^2/ρ^2 := sq_sqrt (by positivity)
  rw [siteRadius,h]
  have hw : sqrt (1-(1/gnomonicFactor ρ R)^2) = R/(ρ*gnomonicFactor ρ R) := by
    have he : 1-(1/gnomonicFactor ρ R)^2 = (R/(ρ*gnomonicFactor ρ R))^2 := by
      have hm : gnomonicFactor ρ R ^ 2 * ρ^2 = ρ^2+R^2 := by
        rw [hs,add_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')]
      field_simp
      linarith [hm]
    rw [he,sqrt_sq (by positivity)]
  rw [hw]
  field_simp

theorem correction_formula_on_cell {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    {i : Fin N} {y : Point} (hi : y ∈ voronoiCell X i) (hclip : y ∈ sphericalClip (X i) (densityScale N) clipRadius)
    (hne : y ≠ X i) :
    placedCorrection hN X y = cellTrial X i y + log ‖flatCoordinate (densityScale N) (X i) y‖ +
      poleScaleCorrection (densityScale N) (X i) y - regularPotential X i y := by
  have hp : 0<densityScale N := by unfold densityScale; positivity
  have ha : ∀ j, y ≠ X j := by
    intro j he
    have h := hi j
    rw [he,dist_self] at h
    exact hne (he.trans (dist_le_zero.mp h))
  have h := placedTrial_off_poles hN X ha
  rw [trialPotential,placedTrial_on_cell hN hx hs hi] at h
  have hco := (clip_coords hclip).1
  have hcn : centeredCoord (X i) y ≠ 0 := by rintro he; rw [he,chartPoint_zero,neg_neg] at hco; exact hne hco.symm
  have hh := physical_log_conversion (X i) hp hcn (clip_coords hclip).2
  rw [hco] at hh
  rw [flatCoordinate_norm hp hclip,poleScaleCorrection]
  linarith [remove_log_pole X i y]

end SphericalLogEnergy
