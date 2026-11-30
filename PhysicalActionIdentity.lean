/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalRayIdentity
import ComplexActionError

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set MeasureTheory

theorem real_ray_parameters {d₀ m₀ w₀ d m w u : ℝ} (H : ComplexParameters d₀ m₀ w₀ d m w)
    (hu : u∈Icc (-1:ℝ) 1) :
    let θ := m+w*u
    let L := sectorLength d θ
    0<d ∧ 0<cos θ ∧ 0.036<L^2 ∧ L<0.631 ∧ |L^2-inradius^2|<0.23 ∧ |6*w/π|≤2.2 := by
  let θ := m+w*u
  let L := sectorLength d θ
  have ht : (m:ℂ)+w*(u:ℂ)=(θ:ℂ) := by dsimp [θ]; push_cast; rfl
  have hL : (d:ℂ)/Complex.cos (θ:ℂ)=(L:ℂ) := by dsimp [L,sectorLength]; push_cast; rfl
  obtain ⟨z,hn,he⟩ := unit_segment_image hu
  obtain ⟨hp,_,hA,_⟩ := ellipse_domain H (z:=z) (by rw [hn]) (by rw [hn]; norm_num)
  rw [he] at hp
  have hd : 0<d := hp.distance
  have hc := hp.cosine
  rw [ht,←Complex.ofReal_cos,Complex.ofReal_re] at hc
  have hpos : 0<L := div_pos hd hc
  obtain ⟨hl,hR,hS,_⟩ := interior_parameter_disk_strong H hu
  rw [ht,hL,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos] at hl hR
  rw [ht,hL,←Complex.ofReal_pow,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hS
  have ha : ‖((6*w/π:ℝ):ℂ)‖≤2.2 := by push_cast; exact hA
  exact ⟨hd,hc,by nlinarith only [(sq_le_sq₀ (by norm_num) hpos.le).mpr hl],hR.trans_lt (by norm_num),
    hS.trans_lt (by norm_num),by simpa only [Complex.norm_real,Real.norm_eq_abs] using ha⟩

/-- The equality holds throughout the real parameter neighborhood used to take
derivatives, including points outside the clipped-sector admissibility inequalities. -/
theorem physical_action_error_identity {d₀ m₀ w₀ d m w : ℝ} (H : ComplexParameters d₀ m₀ w₀ d m w)
    (hw : 0≤w) (he : ContinuousOn (raySeriesError d m w) (Icc (-1:ℝ) 1)) :
    ((exactMargin d m w-latticeModel.finiteAction d m w:ℝ):ℂ)=complexActionError d m w := by
  rcases hw.eq_or_lt with hw | hw
  · subst w
    simp [exactMargin_zero_width,FiniteModel.finiteAction_zero_width,complexActionError,latticeModel]
  have geo (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) := real_ray_parameters H hx
  let F (x : ℝ) := contourIntegrand (d:ℂ) m w x
  let E := raySeriesError (d:ℂ) m w
  have hF : ContinuousOn F (Icc (-1:ℝ) 1) := by
    intro x hx
    obtain ⟨z,hn,he'⟩ := unit_segment_image hx
    have h := (ellipse_domain H (z:=z) (by rw [hn]) (by rw [hn]; norm_num)).1
    rw [he'] at h
    have hd := contour_differentiableAt (d:=fun _ => (d:ℂ)) (m:=fun _ => (m:ℂ)) (w:=fun _ => (w:ℂ))
      (u:=id) (differentiableAt_const (d:ℂ)) (differentiableAt_const (m:ℂ)) (differentiableAt_const (w:ℂ)) differentiableAt_id h
    have hf : ContinuousAt (fun z : ℂ => contourIntegrand d m w z) (x:ℂ) := hd.continuousAt
    have hc := hf.comp (Complex.continuous_ofReal.continuousAt (x:=x))
    exact hc.continuousWithinAt
  have hP (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : (physicalMarginDensity d m w x:ℂ)=F x+E x := by
    obtain ⟨hd,hc,hl,hu,hs,ha⟩ := geo x hx
    exact physical_ray_density_identity hd hw.ne' ha hc hu hl hs
  have hM : ContinuousOn (physicalMarginDensity d m w) (Icc (-1:ℝ) 1) :=
    (Complex.continuous_re.comp_continuousOn (hF.add he)).congr (fun x hx => congrArg Complex.re (hP x hx))
  have hcos (θ : ℝ) (hθ : θ∈uIcc (m-w) (m+w)) : 0<cos θ := by
    rw [uIcc_of_le (by linarith)] at hθ
    have hx : (θ-m)/w∈Icc (-1:ℝ) 1 := ⟨(le_div_iff₀ hw).mpr (by linarith [hθ.1]),
      (div_le_iff₀ hw).mpr (by linarith [hθ.2])⟩
    have h := (geo _ hx).2.1
    rwa [show m+w*((θ-m)/w)=θ by field_simp; ring] at h
  have hsin (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) := (geo x hx).2.1
  have hI : IntervalIntegrable (fun u => physicalRayAction d m w (m+w*u)) volume (-1:ℝ) 1 := by
    have hMi : IntervalIntegrable (physicalMarginDensity d m w) volume (-1:ℝ) 1 := by
      apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le (by norm_num)]
    have h := (hMi.add ((area_integrand_integrable_of_cos (d:=d) hsin).const_mul edgePressure)).add
      (intervalIntegrable_const (c:=angleCoefficient))
    convert h using 1
    funext x
    simp [physicalMarginDensity] <;> ring
  have hFint : IntervalIntegrable F volume (-1:ℝ) 1 := by apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le (by norm_num)]
  have hEint : IntervalIntegrable E volume (-1:ℝ) 1 := by apply ContinuousOn.intervalIntegrable; simpa [E,uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using he
  have hIcast : ((∫ x in (-1:ℝ)..1,physicalMarginDensity d m w x : ℝ):ℂ) =
      (∫ x in (-1:ℝ)..1,F x)+(∫ x in (-1:ℝ)..1,E x) := by
    rw [←intervalIntegral.integral_ofReal,←intervalIntegral.integral_add hFint hEint]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    exact hP
  have hn (i : Fin 96) : F (Gauss.node i)=(latticeModel.integrand d m w (Gauss.node i):ℂ) := by
    obtain ⟨hd,hc,hl,hu,_,_⟩ := geo _ (Gauss.node_in_unit_interval i)
    apply contourIntegrand_real hd hc hl.le
    have hpos := div_pos hd hc
    exact ((sq_le_sq₀ hpos.le (by norm_num)).mpr hu.le).trans (by norm_num)
  have hsum : (∑ i,(Gauss.weight i:ℂ)*F (Gauss.node i))=
      ((∑ i,Gauss.weight i*latticeModel.integrand d m w (Gauss.node i):ℝ):ℂ) := by
    simp only [hn,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [normalized_exact_margin_of_cos hcos hsin hI,FiniteModel.finiteAction]
  unfold complexActionError
  change _=(w:ℂ)*(∫ x in (-1:ℝ)..1,E x)+((w:ℂ)*(∫ x in (-1:ℝ)..1,F x)-
    (w:ℂ)*(∑ i,(Gauss.weight i:ℂ)*F (Gauss.node i)))
  rw [hsum]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul]
  rw [hIcast]
  change (_-(facetCoefficient:ℂ))-(_-(facetCoefficient:ℂ))=_
  ring

end SphericalLogEnergy.Sector
