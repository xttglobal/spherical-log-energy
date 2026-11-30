/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceHexagonMoments
import ReferenceHexagonRays
import ReferenceHexagonPolarMean

noncomputable section
namespace SphericalLogEnergy.Sector.ReferenceGreen
open Set Real Triangular MeasureTheory Stationarity

def topReg (u : ℝ) := regularAt (u,1)
def bulkEnergy (p : ParameterRectangle) := width*lengthAt p.1*radiusAt p*((slopeAt p).re^2+(slopeAt p).im^2)
def bulkFirst (p : ParameterRectangle) := width*lengthAt p.1*radiusAt p^2*(slopeAt p).re
def topBase (u : ℝ) :=
  let l := lengthAt u
  π*l^4/8-l^2/2+log l/(2*π)-(singularRadial l+topReg u)*(l^2-1/π)
def topMass (u : ℝ) :=
  let l := lengthAt u
  polePrimitive l+(vertexValue+topReg u)*l^2/2

private theorem top_bounds {u : ℝ} (hu : u∈Icc (-1:ℝ) 1) :
    (u,(1:ℝ))∈rectangle := ⟨hu,by constructor <;> norm_num⟩

theorem length_cont {u : ℝ} (hu : u∈Icc (-1:ℝ) 1) : ContinuousAt lengthAt u :=
  (length_deriv (bounds (top_bounds hu)).2.1.ne').continuousAt

theorem topReg_cont {u : ℝ} (hu : u∈Icc (-1:ℝ) 1) : ContinuousAt topReg u :=
  (regular_smooth (top_bounds hu)).continuousAt.comp (f:=fun v : ℝ => (v,(1:ℝ))) (continuous_id.prodMk continuous_const).continuousAt

theorem bulks_continuous : ContinuousOn bulkEnergy rectangle ∧ ContinuousOn bulkFirst rectangle := by
  have sl {p : ParameterRectangle} (hp : p∈rectangle) : ContinuousAt slopeAt p := by
    change ContinuousAt ((fun q : ParameterRectangle => polarSlope q.1 q.2) ∘ coordinates) p
    exact (polar_slope_smooth (θ:=angleAt p.1) (bounds hp).2.2.2.2).continuousAt.comp (f:=coordinates) (coords_smooth hp).continuousAt
  constructor <;> intro p hp
  · exact (((continuousAt_const.mul ((length_cont hp.1).comp continuous_fst.continuousAt)).mul
      (radius_smooth hp).continuousAt).mul (((Complex.continuous_re.continuousAt.comp (sl hp)).pow 2).add
        ((Complex.continuous_im.continuousAt.comp (sl hp)).pow 2))).continuousWithinAt
  · exact (((continuousAt_const.mul ((length_cont hp.1).comp continuous_fst.continuousAt)).mul
      ((radius_smooth hp).continuousAt.pow 2)).mul (Complex.continuous_re.continuousAt.comp (sl hp))).continuousWithinAt

theorem inner_integrable {F : ParameterRectangle → ℝ} (hc : ContinuousOn F rectangle) :
    IntervalIntegrable (fun u => ∫ s in (0:ℝ)..1,F (u,s)) volume (-1:ℝ) 1 := by
  have hf := hc.integrableOn_compact (μ:=volume) (isCompact_Icc.prod isCompact_Icc)
  change IntegrableOn F (Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1) at hf
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict] at hf
  have h := hf.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  simp_rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc]
  exact h.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

theorem base_mass_integrable :
    IntervalIntegrable (fun u => width*topBase u) volume (-1:ℝ) 1 ∧
    IntervalIntegrable (fun u => width*topMass u) volume (-1:ℝ) 1 := by
  constructor <;> apply ContinuousOn.intervalIntegrable <;>
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] <;> intro u hu <;>
    have l := length_cont hu <;> have t := topReg_cont hu <;>
    have h := (bounds (top_bounds hu)).2.2.1.ne' <;>
    simp only [topBase,topMass,polePrimitive,singularRadial] <;> apply ContinuousAt.continuousWithinAt <;> fun_prop (disch:=assumption)

theorem top_trace {u : ℝ} (hu : u∈Icc (-1:ℝ) 1) :
    edgeTrace (lengthAt u)=singularRadial (lengthAt u)+topReg u := by
  have h := reference_facet_trace (bounds (top_bounds hu)).1
  simpa only [topReg,regularAt,fieldAt,radiusAt,one_mul,lengthAt,add_assoc] using h

theorem radial_scale (f : ℝ → ℝ) (u : ℝ) :
    width*(∫ r in (0:ℝ)..lengthAt u, f r)=
      ∫ s in (0:ℝ)..1,width*lengthAt u*f (radiusAt (u,s)) := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a:=(0:ℝ)) (b:=1) f (lengthAt u)
  rw [zero_mul,one_mul,smul_eq_mul] at h
  rw [←h,←mul_assoc,←intervalIntegral.integral_const_mul]; rfl

theorem action_reduction :
    straightAction inradius 0 (π/6)=
      (∫ u in (-1:ℝ)..1,width*topBase u) - rectangleIntegral bulkEnergy/(2*π) := by
  rw [normalized_straight_action,←intervalIntegral.integral_const_mul]
  have he := inner_integrable bulks_continuous.1
  change _ = (∫ u in (-1:ℝ)..1,width*topBase u) - (∫ u in (-1:ℝ)..1, ∫ s in (0:ℝ)..1,bulkEnergy (u,s))/(2*π)
  rw [←intervalIntegral.integral_div,←intervalIntegral.integral_sub base_mass_integrable.1 (he.div_const _)]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro u hu
  have wt : 0<width := by unfold width; positivity
  have ht : angleAt u∈Ioo (-(π/6)) (π/6) := by
    unfold angleAt
    constructor <;> nlinarith [mul_lt_mul_of_pos_left hu.1 wt,mul_lt_mul_of_pos_left hu.2 wt,
      show width=π/6 from rfl]
  have hdir := physical_ray_dirichlet ht
  have hsc := radial_scale (fun r => r*((polarSlope r (angleAt u)).re^2+(polarSlope r (angleAt u)).im^2)) u
  have he' : width*sectorDirichlet inradius 0 (π/6) (angleAt u)=(∫ s in (0:ℝ)..1,bulkEnergy (u,s)) := by
    rw [hdir]; refine Eq.trans hsc ?_; apply intervalIntegral.integral_congr; intro s _; unfold bulkEnergy slopeAt; dsimp only; ring
  dsimp only; rw [zero_add]
  change width*(π*lengthAt u^4/8-lengthAt u^2/2+log (lengthAt u)/(2*π)-edgeTrace (lengthAt u)*(lengthAt u^2-1/π)-
    sectorDirichlet inradius 0 (π/6) (angleAt u)/(2*π))=_
  rw [top_trace (mem_Icc_of_Ioo hu),←he']; unfold topBase; ring

private theorem radial_integration_by_parts {u : ℝ} (hu : u∈Icc (-1:ℝ) 1) :
    (∫ s in (0:ℝ)..1, width*lengthAt u*radiusAt (u,s)*regularAt (u,s)) =
      width*lengthAt u^2/2*topReg u-(∫ s in (0:ℝ)..1,bulkFirst (u,s))/2 := by
  let M := fun s : ℝ => width*radialMoment (u,s)*regularAt (u,s)
  let A := fun s : ℝ => width*lengthAt u*radiusAt (u,s)*regularAt (u,s)
  have smooth (s : ℝ) (hs : s∈uIcc (0:ℝ) 1) : (u,s)∈rectangle :=
    ⟨hu,by simpa only [uIcc_of_le zero_le_one] using hs⟩
  have hA : IntervalIntegrable A volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    have hp := smooth s hs
    have hr := (radius_s (u,s)).continuousAt
    have hU := (along_s ((regular_smooth hp).differentiableAt (by simp))).continuousAt
    exact ((continuousAt_const.mul hr).mul hU).continuousWithinAt
  have hF : IntervalIntegrable (fun s => bulkFirst (u,s)) volume 0 1 :=
    (bulks_continuous.2.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => smooth s hs)).intervalIntegrable
  have hd (s : ℝ) (hs : s∈uIcc (0:ℝ) 1) : HasDerivAt M (A s+bulkFirst (u,s)/2) s := by
    have hp := smooth s hs
    have dm := along_s ((moment_smooth hp).differentiableAt (by simp))
    have dr := along_s ((regular_smooth hp).differentiableAt (by simp))
    apply ((dm.const_mul width).mul dr).congr_deriv
    rw [(moment_partials hp).1,(regular_partials hp).1]; dsimp [A,bulkFirst,radialMoment]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hA.add (hF.div_const 2))
  rw [intervalIntegral.integral_add hA (hF.div_const 2),intervalIntegral.integral_div] at h
  have eq : M 1-M 0=width*lengthAt u^2/2*topReg u := by
    dsimp only [M,radialMoment,radiusAt,topReg]; ring
  rw [eq] at h; change (∫ s in (0:ℝ)..1,A s)=_; linarith

private theorem mass_ray {u : ℝ} (hu : u∈Icc (-1:ℝ) 1) :
    width*(∫ r in (0:ℝ)..lengthAt u,r*thetaPotential (polarPoint r (angleAt u))) =
    width*topMass u-(∫ s in (0:ℝ)..1,bulkFirst (u,s))/2 := by
  let l := lengthAt u
  let R := fun s : ℝ => radiusAt (u,s)
  let A := fun s : ℝ => width*l*(R s*singularRadial (R s))
  let B := fun s : ℝ => width*l*R s*vertexValue
  let C := fun s : ℝ => width*l*R s*regularAt (u,s)
  have bt := bounds (top_bounds hu)
  have rcont : Continuous R := by change Continuous (fun s : ℝ => s*l); fun_prop
  have ai : IntervalIntegrable A volume 0 1 := (continuous_const.mul (pole_density_continuous.comp rcont)).intervalIntegrable ..
  have bi : IntervalIntegrable B volume 0 1 := ((continuous_const.mul rcont).mul continuous_const).intervalIntegrable ..
  have ci : IntervalIntegrable C volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    have hp : (u,s)∈rectangle := ⟨hu,by simpa only [uIcc_of_le zero_le_one] using hs⟩
    exact ((continuousAt_const.mul rcont.continuousAt).mul (along_s ((regular_smooth hp).differentiableAt (by simp))).continuousAt).continuousWithinAt
  have split : width*(∫ r in (0:ℝ)..lengthAt u,r*thetaPotential (polarPoint r (angleAt u))) =
      ∫ s in (0:ℝ)..1, A s+B s+C s := by
    rw [radial_scale]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro s hs
    have hp : (u,s)∈rectangle := ⟨hu,mem_Icc_of_Ioo hs⟩
    have hR : 0<R s := mul_pos hs.1 bt.2.2.1
    have up : R s≤clipRadius := (mul_le_of_le_one_left bt.2.2.1.le hs.2.le).trans bt.2.2.2.1
    have h := polar_potential hR up (angleAt u)
    change width*l*(R s*thetaPotential (polarPoint (R s) (angleAt u)))=A s+B s+C s
    have he : thetaPotential (polarPoint (R s) (angleAt u))=singularRadial (R s)+regularAt (u,s)+vertexValue := by
      change thetaPotential (polarPoint (R s) (angleAt u))=singularRadial (R s)+(coreShift+(harmonicField (polarPoint (R s) (angleAt u))).re)+vertexValue
      linarith
    rw [he]; dsimp [A,B,C]; ring
  have av : (∫ s in (0:ℝ)..1,A s)=width*polePrimitive l := by
    rw [←pole_mass bt.2.2.1.le]
    exact (radial_scale (fun r => r*singularRadial r) u).symm
  have bv : (∫ s in (0:ℝ)..1,B s)=width*l^2*vertexValue/2 := by
    have he : B=(fun s => (width*l^2*vertexValue)*s) := funext fun s => by dsimp [B,R,l,radiusAt]; ring
    rw [he,intervalIntegral.integral_const_mul,integral_id]; ring
  have cv := radial_integration_by_parts hu
  change (∫ s in (0:ℝ)..1,C s)=_ at cv
  rw [split,intervalIntegral.integral_add (ai.add bi) ci,intervalIntegral.integral_add ai bi,av,bv,cv]
  dsimp [topMass,l]; ring

theorem mass_reduction :
    (∫ u in (-1:ℝ)..1,width*topMass u) - rectangleIntegral bulkFirst/2=0 := by
  let f := fun θ : ℝ => ∫ r in (0:ℝ)..sectorLength inradius θ,r*thetaPotential (polarPoint r θ)
  have hh := intervalIntegral.smul_integral_comp_mul_left (a:=(-1:ℝ)) (b:=1) f width
  rw [mul_neg_one,mul_one,smul_eq_mul,←intervalIntegral.integral_const_mul] at hh
  have hmean : (∫ θ in (-width)..width,f θ)=0 := reference_sector_green_mean
  rw [hmean] at hh
  have he := inner_integrable bulks_continuous.2
  change (∫ u in (-1:ℝ)..1,width*topMass u) - (∫ u in (-1:ℝ)..1,∫ s in (0:ℝ)..1,bulkFirst (u,s))/2=0
  rw [←intervalIntegral.integral_div,←intervalIntegral.integral_sub base_mass_integrable.2 (he.div_const 2)]
  refine Eq.trans (intervalIntegral.integral_congr ?_) hh
  intro u hu
  rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hu
  exact (mass_ray hu).symm

end SphericalLogEnergy.Sector.ReferenceGreen
