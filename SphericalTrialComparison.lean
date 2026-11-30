/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalCutoffDomains

noncomputable section
open MeasureTheory Set Filter Finset Real
open scoped Topology NNReal InnerProductSpace
namespace SphericalLogEnergy

/-- The trial and the reference have the same unit logarithmic pole at each site.
Their regular difference is f and its physical tangential gradient is G. -/
def trialPotential {N : ℕ} (X : Configuration N) (f : Point → ℝ) (y : Point) :=
  configurationPotential X y + f y

def trialPoleValue {N : ℕ} (X : Configuration N) (f : Point → ℝ) (i : Fin N) :=
  regularPotential X i (X i) + f (X i)

def trialGradient {N : ℕ} (X : Configuration N) (G : Point → Space) (y : Point) :=
  (∑ i, poleGradient (X i) y) + G y

def dirichletIntegral (p : Point) (G : Point → Space) :=
  (∫ y, ‖G y‖^2 ∂sphereArea p)/(2*π)

def excisedTrialEnergy {N : ℕ} (p : Point) (X : Configuration N) (G : Point → Space) (ε : ℝ) :=
  (∫ y in capsExterior X ε, ‖trialGradient X G y‖^2 ∂sphereArea p)/(2*π) - (N:ℝ)*log ε⁻¹

private def crossSum {N : ℕ} (v : Fin N → Space) :=
  ∑ i, ∑ j ∈ univ.erase i, ⟪v i,v j⟫_ℝ

private def regularIntegrand {N : ℕ} (v : Fin N → Space) (u : Space) :=
  crossSum v + 2*(∑ i, ⟪v i,u⟫_ℝ) + ‖u‖^2

private theorem expand_norm {N : ℕ} (v : Fin N → Space) (u : Space) :
    ‖(∑ i, v i) + u‖^2 = (∑ i, ‖v i‖^2) + regularIntegrand v u := by
  have he (i : Fin N) : ∑ j, ⟪v i,v j⟫_ℝ = ‖v i‖^2 + ∑ j ∈ univ.erase i, ⟪v i,v j⟫_ℝ := by
    rw [← Finset.add_sum_erase univ _ (mem_univ i),real_inner_self_eq_norm_sq]
  have hv : ‖∑ i, v i‖^2 = (∑ i, ‖v i‖^2) + crossSum v := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    simp_rw [inner_sum,he]
    rw [Finset.sum_add_distrib]; rfl
  rw [norm_add_sq_real,hv,sum_inner]
  dsimp [regularIntegrand]
  ring

private theorem test_integrable (p : Point) {f : Point → ℝ} (hf : Continuous f) :
    Integrable f (sphereArea p) := by
  obtain ⟨M,hM⟩ := (isCompact_range hf.norm).bddAbove
  exact (integrable_const M).mono' hf.aestronglyMeasurable (.of_forall fun y => hM (mem_range_self y))

private theorem integral_cross {N : ℕ} (p : Point) {X : Configuration N} (hi : Function.Injective X) :
    Integrable (fun y => crossSum (fun i => poleGradient (X i) y)) (sphereArea p) ∧
    (∫ y, crossSum (fun i => poleGradient (X i) y) ∂sphereArea p) =
      2*π*(orderedEnergy X-((N:ℝ)^2-N)*background) := by
  classical
  have hp (i j : Fin N) (hne : i ≠ j) : Integrable
      (fun y => ⟪poleGradient (X i) y,poleGradient (X j) y⟫_ℝ) (sphereArea p) := by
    refine (spherical_gradient_product_integrable p (hi.ne hne)).mono'
      (continuous_inner.measurable.comp ((poleGradient_measurable _).prodMk (poleGradient_measurable _))).aestronglyMeasurable ?_
    exact .of_forall fun y => (abs_real_inner_le_norm ..).trans (mul_le_mul (poleGradient_norm_le ..)
      (poleGradient_norm_le ..) (norm_nonneg _) (inv_nonneg.mpr dist_nonneg))
  have hrow (i : Fin N) := integrable_finsetSum (univ.erase i) (fun j hj => hp i j (ne_of_mem_erase hj).symm)
  refine ⟨integrable_finsetSum _ (fun i _ => hrow i),?_⟩
  unfold crossSum orderedEnergy
  rw [integral_finsetSum _ (fun i _ => hrow i)]
  simp_rw [integral_finsetSum _ (fun j hj => hp _ j (ne_of_mem_erase hj).symm)]
  calc
    _ = ∑ i, ∑ j ∈ univ.erase i, 2*π*(-log (dist (X i) (X j))-background) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl fun j hj => spherical_cross_interaction p (hi.ne (ne_of_mem_erase hj).symm)
    _ = _ := by
      simp_rw [← Finset.mul_sum,Finset.sum_sub_distrib]
      by_cases hN : N=0
      · subst N; simp
      have hN' : 1 ≤ N := Nat.pos_of_ne_zero hN
      simp [Finset.card_erase_of_mem,nsmul_eq_mul,Nat.cast_sub hN']
      ring

/-- The full finite-N comparison, including a limit of true cap-excised spherical
Dirichlet integrals and the exact nonnegative remainder. -/
theorem spherical_trial_comparison {N : ℕ} (p : Point) {X : Configuration N} (hi : Function.Injective X)
    {f : Point → ℝ} {G : Point → Space} {L : ℝ≥0} (hf : LipschitzWith L f) (hm : Measurable G)
    (hB : ∃ B : ℝ, ∀ y, ‖G y‖ ≤ B) (hG : HasMeridianGradient f G) :
    ∃ D : ℝ, Tendsto (excisedTrialEnergy p X G) (𝓝[>] 0) (𝓝 D) ∧
      orderedEnergy X - background*(N:ℝ)^2 =
        2*(∑ i, trialPoleValue X f i) - (N:ℝ)/(2*π)*(∫ y, trialPotential X f y ∂sphereArea p)
          - D + dirichletIntegral p G ∧
      2*(∑ i, trialPoleValue X f i) - (N:ℝ)/(2*π)*(∫ y, trialPotential X f y ∂sphereArea p)
        - D ≤ orderedEnergy X - background*(N:ℝ)^2 := by
  classical
  let v (y : Point) (i : Fin N) := poleGradient (X i) y
  let b (y : Point) := regularIntegrand (v y) (G y)
  let μ := sphereArea p
  obtain ⟨B,hbound⟩ := hB
  have hu : Integrable (fun y => ‖G y‖^2) μ := by
    apply (integrable_const (B^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
    exact .of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hbound y))).mpr (hbound y)
  have hmixed (i : Fin N) : Integrable (fun y => ⟪v y i,G y⟫_ℝ) μ := by
    apply ((spherical_reciprocal_integrable p (X i)).mul_const B).mono'
      (continuous_inner.measurable.comp ((poleGradient_measurable _).prodMk hm)).aestronglyMeasurable
    exact .of_forall fun y => (abs_real_inner_le_norm ..).trans (mul_le_mul (poleGradient_norm_le ..)
      (hbound y) (norm_nonneg _) (inv_nonneg.mpr dist_nonneg))
  have hs := integrable_finsetSum univ (fun i _ => hmixed i)
  have hc := integral_cross p hi
  have hb : Integrable b μ := (hc.1.add (hs.const_mul 2)).add hu
  let D := -(N:ℝ)*background + (∫ y, b y ∂μ)/(2*π)
  refine ⟨D,?_,?_⟩
  · have t := (tendsto_finsetSum univ (fun i _ => exterior_self_renormalized p hi i)).add
      ((integral_capsExterior_tendsto p X hb).div_const (2*π))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg] at t
    change Tendsto _ _ (𝓝 (-(N:ℝ)*background + _))
    rw [neg_mul]
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [excisedTrialEnergy,trialGradient]
    simp_rw [expand_norm]
    rw [integral_add (integrable_finsetSum univ (fun i _ => exterior_self_integrable p X i hε)) hb.integrableOn,
      integral_finsetSum univ (fun i _ => exterior_self_integrable p X i hε),
      Finset.sum_sub_distrib,← Finset.sum_div]
    simp [nsmul_eq_mul,b,v,μ]
    ring
  · have hpot : (∫ y, trialPotential X f y ∂μ) = 4*π*background*N + ∫ y, f y ∂μ := by
      have hn : Integrable (configurationPotential X) μ :=
        integrable_finsetSum univ (fun i _ => sphere_log_integrable p (X i))
      change (∫ y, configurationPotential X y + f y ∂μ) = _
      rw [integral_add hn (test_integrable p hf.continuous)]
      exact congrArg (· + ∫ y, f y ∂μ) (configuration_spherical_mean p X)
    have hreg : (∑ i, trialPoleValue X f i) = orderedEnergy X + ∑ i, f (X i) := by
      simp only [trialPoleValue,Finset.sum_add_distrib,sum_regular_parts]
    have hbval : (∫ y, b y ∂μ) =
        2*π*(orderedEnergy X-((N:ℝ)^2-N)*background) +
        2*(2*π*(∑ i, f (X i)) - N*((∫ y, f y ∂μ)/2)) + ∫ y, ‖G y‖^2 ∂μ := by
      change (∫ y, crossSum (v y) + 2*(∑ i, ⟪v y i,G y⟫_ℝ) + ‖G y‖^2 ∂μ) = _
      have hcv : Integrable (fun y => crossSum (v y)) μ := hc.1
      have hmix : Integrable (fun y => 2*∑ i, ⟪v y i,G y⟫_ℝ) μ := hs.const_mul 2
      have hboth : Integrable (fun y => crossSum (v y) + 2*∑ i, ⟪v y i,G y⟫_ℝ) μ := hcv.add hmix
      rw [integral_add hboth hu,integral_add hcv hmix,integral_const_mul,integral_finsetSum univ (fun i _ => hmixed i),
        show (∫ y, crossSum (v y) ∂μ) = _ from hc.2]
      simp_rw [show ∀ i : Fin N, (∫ y, ⟪v y i,G y⟫_ℝ ∂μ) =
          2*π*f (X i)-(∫ y, f y ∂μ)/2 from fun i => poleGradient_pairing p (X i) hf hm ⟨B,hbound⟩ hG,
        Finset.sum_sub_distrib,← Finset.mul_sum]
      simp [nsmul_eq_mul]
    have hD0 : 0 ≤ dirichletIntegral p G := div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    have hmain : orderedEnergy X - background*(N:ℝ)^2 =
        2*(∑ i, trialPoleValue X f i) - (N:ℝ)/(2*π)*(∫ y, trialPotential X f y ∂μ)
          - D + dirichletIntegral p G := by
      rw [hreg,hpot]
      dsimp only [D,dirichletIntegral]
      rw [hbval]
      change _ = _ - _ - _ + (∫ y, ‖G y‖^2 ∂μ)/(2*π)
      field_simp
      <;> ring
    exact ⟨hmain,by change _ ≤ _; linarith only [hmain,hD0]⟩

end SphericalLogEnergy
