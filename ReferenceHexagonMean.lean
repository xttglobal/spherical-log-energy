/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceHexagonGeometry
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace SphericalLogEnergy.Triangular
open Set Real MeasureTheory Filter
open scoped Topology

private theorem a_pos : 0<spacing := by unfold spacing; positivity
private theorem b_pos : 0<spacing*tau.im := mul_pos a_pos (show 0<tau.im by change 0<sqrt 3/2; positivity)

theorem referencePoint_preserves_area : MeasurePreserving (fun v : ℝ × ℝ => referencePoint v.1 v.2) := by
  let b := spacing*tau.im
  have hdet : spacing*b=1 := by rw [show spacing*b=spacing^2*tau.im by dsimp [b]; ring,area_one]
  have hn : b≠0 := b_pos.ne'
  let D := Prod.map (fun x : ℝ => spacing*x) (fun y : ℝ => b*y)
  have hD : MeasurePreserving D volume volume := by
    refine ⟨(measurable_const_mul spacing).prodMap (measurable_const_mul b),?_⟩
    rw [Measure.volume_eq_prod]
    unfold D
    rw [←Measure.map_prod_map _ _ (measurable_const_mul spacing) (measurable_const_mul b),
      Real.map_volume_mul_left a_pos.ne',Real.map_volume_mul_left hn,Measure.prod_smul_left,Measure.prod_smul_right,
      smul_smul,←ENNReal.ofReal_mul (abs_nonneg _),←abs_mul,←mul_inv, hdet,inv_one,abs_one,ENNReal.ofReal_one,one_smul]
  exact (Complex.volume_preserving_equiv_real_prod.symm).comp hD

def hexRowIntegral (y : ℝ) := (Icc (-(2/3:ℝ)) (2/3)).indicator
    (fun t => ∫ x in -(hexHalfWidth t)..hexHalfWidth t, referenceRow t x) y

private theorem row_slice (y : ℝ) :
    (∫ x : ℝ, referenceHexagon.indicator thetaPotential (referencePoint x y))=hexRowIntegral y := by
  let T := Icc (-(2/3:ℝ)) (2/3)
  let b := hexHalfWidth y
  by_cases hy : y∈T
  · have hb : 0≤b := by
      apply le_min (by norm_num)
      have h := abs_le.mpr hy
      linarith
    rw [hexRowIntegral,indicator_of_mem hy,intervalIntegral.integral_of_le (neg_le_self hb),←integral_Icc_eq_integral_Ioc,←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x∈Icc (-b) b
    · rw [indicator_of_mem ((referencePoint_in_hexagon x y).mpr ⟨hy,hx⟩),indicator_of_mem hx]; rfl
    · rw [indicator_of_notMem (fun h => hx ((referencePoint_in_hexagon x y).mp h).2),indicator_of_notMem hx]
  · rw [hexRowIntegral,indicator_of_notMem hy]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    exact indicator_of_notMem (fun h => hy ((referencePoint_in_hexagon x y).mp h).1) _

private theorem hexRow_integral_and_integrable :
    (∫ z in referenceHexagon, thetaPotential z)=(∫ y,hexRowIntegral y) ∧ Integrable hexRowIntegral := by
  let F := referenceHexagon.indicator thetaPotential
  have hF : Integrable F := (integrable_indicator_iff referenceHexagon_closed.measurableSet).mpr
    (thetaPotential_locallyIntegrable.integrableOn_isCompact referenceHexagon_compact)
  let f := fun v : ℝ × ℝ => F (referencePoint v.1 v.2)
  have hf : Integrable f := referencePoint_preserves_area.integrable_comp_of_integrable hF
  have hfp : Integrable f (volume.prod volume) := by rwa [←Measure.volume_eq_prod]
  have he (y : ℝ) : (∫ x : ℝ,f (x,y))=hexRowIntegral y := row_slice y
  constructor
  · rw [←integral_indicator referenceHexagon_closed.measurableSet]
    change (∫ z, F z)=_
    calc
      _ = ∫ v : ℝ × ℝ,f v := by
        rw [←referencePoint_preserves_area.map_eq] at hF ⊢
        exact integral_map referencePoint_preserves_area.measurable.aemeasurable hF.aestronglyMeasurable
      _ = ∫ y, ∫ x : ℝ,f (x,y) := by rw [Measure.volume_eq_prod,integral_prod_symm f hfp]
      _ = _ := integral_congr_ae (ae_of_all _ he)
  · exact hfp.integral_prod_right.congr (ae_of_all _ he)

private theorem centered_period (y : ℝ) : (∫ x in (-(1/2:ℝ))..(1/2),referenceRow y x)=referencePeriodMean y := by
  simpa only [referencePeriodMean,show -(1/2:ℝ)+1=1/2 by norm_num,zero_add] using (referenceRow_periodic y).intervalIntegral_add_eq (-(1/2:ℝ)) 0

private theorem mean_period_at_height {y : ℝ} (hy : ∀ k : ℤ, y≠k) : referencePeriodMean (y+1)=referencePeriodMean y := by
  unfold referencePeriodMean
  have hs := (referenceRow_periodic (y+1)).intervalIntegral_add_eq (1/2) 0
  rw [zero_add] at hs
  rw [←hs]
  rw [show (1/2:ℝ)=0+1/2 by norm_num,show (0+1/2:ℝ)+1=1+1/2 by norm_num,
    ←intervalIntegral.integral_comp_add_right (f:=referenceRow (y+1)) (a := 0) (b := 1) (1/2)]
  apply intervalIntegral.integral_congr
  intro x _
  exact referenceRow_translate hy x

private theorem row_pair_at_height {y : ℝ} (hy : y∈Ioo (0:ℝ) 1) :
    hexRowIntegral y+hexRowIntegral (y-1)=referencePeriodMean y := by
  have hp : 0≤y := hy.1.le
  have hm : y-1≤0 := by linarith [hy.2]
  by_cases hlo : y<1/3
  · have hy₁ : y∈Icc (-(2/3:ℝ)) (2/3) := ⟨by linarith,by linarith⟩
    have hy₂ : y-1∉Icc (-(2/3:ℝ)) (2/3) := fun h => by linarith [h.1]
    simp only [hexRowIntegral,indicator_of_mem hy₁,indicator_of_notMem hy₂,hexHalfWidth,abs_of_nonneg hp,min_eq_left (by linarith : (1/2:ℝ)≤1-3*y/2),add_zero]
    exact centered_period y
  by_cases hhi : 2/3<y
  · have hy₁ : y∉Icc (-(2/3:ℝ)) (2/3) := fun h => by linarith [h.2]
    have hy₂ : y-1∈Icc (-(2/3:ℝ)) (2/3) := ⟨by linarith,by linarith [hy.2]⟩
    simp only [hexRowIntegral,indicator_of_notMem hy₁,indicator_of_mem hy₂,hexHalfWidth,abs_of_nonpos hm,min_eq_left (by linarith : (1/2:ℝ)≤1-3* (-(y-1))/2),zero_add]
    rw [centered_period]
    have hn (k : ℤ) : y-1≠k := by
      intro h
      have hk : (-1:ℝ)<(k:ℝ) := by linarith [hy.1]
      have hk' : (k:ℝ)<0 := by linarith [hy.2]
      have h₁ : (-1:ℤ)<k := by exact_mod_cast hk
      have h₂ : k<0 := by exact_mod_cast hk'
      omega
    simpa only [sub_add_cancel] using (mean_period_at_height hn).symm
  have hA : y∈Icc (1/3:ℝ) (2/3) := ⟨not_lt.mp hlo,not_lt.mp hhi⟩
  have hy₁ : y∈Icc (-(2/3:ℝ)) (2/3) := ⟨by linarith,hA.2⟩
  have hy₂ : y-1∈Icc (-(2/3:ℝ)) (2/3) := ⟨by linarith [hA.1],by linarith [hA.2]⟩
  simp only [hexRowIntegral,indicator_of_mem hy₁,indicator_of_mem hy₂,hexHalfWidth,abs_of_nonneg hp,abs_of_nonpos hm,
    min_eq_right (by linarith [hA.1] : 1-3*y/2≤1/2),min_eq_right (by linarith [hA.2] : 1-3*(-(y-1))/2≤1/2)]
  rw [show 1-3*(-(y-1))/2=1/2-(1-3*y/2) by ring]
  exact reference_cap_pair hA

/-- The physical Green function has zero integral on its regular Voronoi
hexagon. The translated caps reconstruct precisely one rectangular period. -/
theorem thetaPotential_hexagon_mean : (∫ z in referenceHexagon,thetaPotential z)=0 := by
  obtain ⟨he,hi⟩ := hexRow_integral_and_integrable
  rw [he]
  have hs (y : ℝ) (hy : y∉Ioc (-1:ℝ) 1) : hexRowIntegral y=0 := by
    apply indicator_of_notMem
    intro h
    exact hy ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hs,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  have h₁ : IntervalIntegrable hexRowIntegral volume (-1) 0 := hi.intervalIntegrable
  have h₂ : IntervalIntegrable hexRowIntegral volume 0 1 := hi.intervalIntegrable
  rw [←intervalIntegral.integral_add_adjacent_intervals h₁ h₂,add_comm]
  have ht := h₁.comp_add_right (-1)
  have hi' : IntervalIntegrable (fun y => hexRowIntegral (y-1)) volume 0 1 := by
    norm_num [sub_eq_add_neg] at ht ⊢
    exact ht
  rw [←show (∫ y in (0:ℝ)..1,hexRowIntegral (y-1))=(∫ y in (-1:ℝ)..0,hexRowIntegral y) by rw [intervalIntegral.integral_comp_sub_right]; norm_num,
    ←intervalIntegral.integral_add h₂ hi']
  refine Eq.trans ?_ referencePeriodMean_zero
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro y hy
  exact row_pair_at_height hy

end SphericalLogEnergy.Triangular
