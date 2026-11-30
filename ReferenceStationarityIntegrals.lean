/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceStationarityRectangle

noncomputable section
namespace SphericalLogEnergy.Sector.Stationarity
open Set Filter Topology MeasureTheory

theorem interval_derivative {F : ℝ × ℝ → ℝ} {a b t : ℝ} (ab : a ≤ b)
    (h : ∀ x∈Icc a b, ContDiffAt ℝ 1 F (t,x)) :
    HasDerivAt (fun v => ∫ x in a..b,F (v,x)) (∫ x in a..b,velocity F (t,x)) t := by
  simpa only [intervalIntegral.integral_of_le ab,integral_Icc_eq_integral_Ioc] using
    compact_integral_deriv volume isCompact_Icc h

theorem interval_zero {F : ℝ × ℝ → ℝ} {a b t : ℝ} (ab : a ≤ b)
    (h : ∀ x∈Icc a b, ContDiffAt ℝ 1 F (t,x))
    (d : ∀ x∈Icc a b,HasDerivAt (fun v => F (v,x)) 0 t) :
    HasDerivAt (fun v => ∫ x in a..b,F (v,x)) 0 t := by
  apply (interval_derivative ab h).congr_deriv
  rw [show (∫ x in a..b,velocity F (t,x))=∫ _ in a..b,(0:ℝ) by
    apply intervalIntegral.integral_congr; intro x hx; rw [uIcc_of_le ab] at hx
    exact (velocity_hasDeriv ((h x hx).differentiableAt one_ne_zero)).unique (d x hx)]
  simp

theorem rectangle_derivative {F : ℝ × ParameterRectangle → ℝ} {t : ℝ}
    (h : ∀ p∈rectangle, ContDiffAt ℝ 1 F (t,p)) :
    HasDerivAt (fun v => rectangleIntegral (fun p => F (v,p)))
      (∫ p in rectangle,velocity F (t,p)) t := by
  let U := interior {q : ℝ × ParameterRectangle | ContDiffAt ℝ 1 F q}
  have inc : ({t}: Set ℝ) ×ˢ rectangle ⊆ U := by
    rintro ⟨x,p⟩ ⟨hx,hp⟩; obtain rfl : x=t := hx
    exact mem_interior_iff_mem_nhds.mpr ((h p hp).eventually (by simp))
  have compact : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A,B,oa,_,ta,rb,H⟩ := generalized_tube_lemma isCompact_singleton compact isOpen_interior inc
  apply (compact_integral_deriv volume compact h).congr_of_eventuallyEq
  filter_upwards [oa.mem_nhds (ta (mem_singleton _))] with v hv
  apply rect_value; intro p hp
  have hh : (v,p)∈U := H (show (v,p)∈A ×ˢ B from ⟨hv,rb hp⟩)
  have sm : ContDiffAt ℝ 1 F (v,p) := interior_subset (s:={q : ℝ × ParameterRectangle | ContDiffAt ℝ 1 F q}) hh
  exact (sm.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem rectangle_zero {F : ℝ × ParameterRectangle → ℝ} {t : ℝ}
    (h : ∀ p∈rectangle, ContDiffAt ℝ 1 F (t,p))
    (d : ∀ p∈rectangle,HasDerivAt (fun v => F (v,p)) 0 t) :
    HasDerivAt (fun v => rectangleIntegral (fun p => F (v,p))) 0 t := by
  apply (rectangle_derivative h).congr_deriv
  have ae := ae_restrict_mem (μ:=volume) (show MeasurableSet rectangle from measurableSet_Icc.prod measurableSet_Icc)
  have eq := integral_congr_ae (ae.mono (fun p hp =>
    (velocity_hasDeriv ((h p hp).differentiableAt one_ne_zero)).unique (d p hp)))
  exact eq.trans (integral_zero ..)

end SphericalLogEnergy.Sector.Stationarity
