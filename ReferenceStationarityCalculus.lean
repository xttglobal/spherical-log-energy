/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Set Filter MeasureTheory Metric
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]

def velocity (F : ℝ × X → ℝ) (p : ℝ × X) := fderiv ℝ F p (1,0)

theorem velocity_continuous {F : ℝ × X → ℝ} {p : ℝ × X} (hf : ContDiffAt ℝ 1 F p) :
    ContinuousAt (velocity F) p :=
  (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

theorem velocity_hasDeriv {F : ℝ × X → ℝ} {t : ℝ} {x : X} (h : DifferentiableAt ℝ F (t,x)) :
    HasDerivAt (fun s => F (s,x)) (velocity F (t,x)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- Differentiation through a compact integral uses only joint C¹ regularity on
the parameter slice. The neighborhood and dominating constant are uniform on K. -/
theorem compact_integral_deriv (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) {F : ℝ × X → ℝ} {t₀ : ℝ}
    (hf : ∀ x∈K, ContDiffAt ℝ 1 F (t₀,x)) :
    HasDerivAt (fun t => ∫ x in K, F (t,x) ∂μ) (∫ x in K, velocity F (t₀,x) ∂μ) t₀ := by
  let U := interior {p : ℝ × X | ContDiffAt ℝ 1 F p}
  have inc : ({t₀} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = t₀ := ht
    exact mem_interior_iff_mem_nhds.mpr ((hf x hx).eventually (by simp))
  obtain ⟨A,B,oA,_,a0,KB,AB⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior inc
  obtain ⟨e,ep,eA⟩ := nhds_basis_closedBall.mem_iff.mp (oA.mem_nhds (a0 (mem_singleton _)))
  let I := closedBall t₀ e
  have h0 : t₀∈I := mem_closedBall_self ep.le
  have good (t : ℝ) (ht : t∈I) (x : X) (hx : x∈K) : ContDiffAt ℝ 1 F (t,x) :=
    interior_subset (AB ⟨eA ht,KB hx⟩)
  have c (t : ℝ) (ht : t∈I) : ContinuousOn (fun x : X => F (t,x)) K :=
    fun x hx => ((good t ht x hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have cv : ContinuousOn (velocity F) (I ×ˢ K) :=
    fun p hp => (velocity_continuous (good p.1 hp.1 p.2 hp.2)).continuousWithinAt
  have cv0 : ContinuousOn (fun x : X => velocity F (t₀,x)) K := by
    intro x hx
    exact ((velocity_continuous (good t₀ h0 x hx)).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall t₀ e).prod hK).bddAbove_image cv.norm
  have nh : I∈𝓝 t₀ := closedBall_mem_nhds _ ep
  have aeK : ∀ᵐ x ∂μ.restrict K, x∈K := ae_restrict_mem hK.measurableSet
  haveI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ:=μ)⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun t x => F (t,x))
    (F':=fun t x => velocity F (t,x)) (bound:=fun _ => M) nh
    (Filter.mem_of_superset nh fun t ht => (c t ht).aestronglyMeasurable hK.measurableSet)
    ((c t₀ h0).integrableOn_compact hK) (cv0.aestronglyMeasurable hK.measurableSet)
    (aeK.mono fun x hx t ht => hM (mem_image_of_mem _ (show (t,x)∈I ×ˢ K from ⟨ht,hx⟩)))
    (integrable_const M) (aeK.mono fun x hx t ht => velocity_hasDeriv ((good t ht x hx).differentiableAt one_ne_zero))).2

end SphericalLogEnergy.Sector.Stationarity
