/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalProfileIdentity
import ComplexModeIntegral
import TailRegularity

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set MeasureTheory Finset

private theorem finite_profile_integral (s ell A T : ℂ) (u : ℝ) :
    (∫ x in (0:ℝ)..1,((finiteRadialProfile s ell A u x)^2+(finiteAngularProfile s ell A T u x)^2)*(x:ℂ)) =
      complexDirichlet (Fin.cases (contourDelta s ell A u) (modeDC s A u))
        (Fin.cases (contourAngularDelta s ell A u T) (modeEC s A u)) := by
  let D : Fin 13 → ℂ := Fin.cases (contourDelta s ell A u) (modeDC s A u)
  let E : Fin 13 → ℂ := Fin.cases (contourAngularDelta s ell A u T) (modeEC s A u)
  rw [←complex_dirichlet_integral D E]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [Fin.sum_univ_succ (fun i : Fin 13 => (modeOrder i:ℂ)*D i*(x:ℂ)^(modeOrder i-1)),
    Fin.sum_univ_succ (fun i : Fin 13 => E i*(x:ℂ)^(modeOrder i-1))]
  simp only [D,E,modeOrder,Fin.cases_zero,Fin.cases_succ,finiteRadialProfile,finiteAngularProfile]
  norm_num

theorem physical_ray_density_identity {d m w u : ℝ} (hd : 0<d) (hw : w≠0) (hA : |6*w/π|≤2.2)
    (hc : 0<cos (m+w*u)) (hR : sectorLength d (m+w*u)<0.631)
    (hl : 0.036<(sectorLength d (m+w*u))^2) (hs : |(sectorLength d (m+w*u))^2-inradius^2|<0.23) :
    (physicalMarginDensity d m w u:ℂ) = contourIntegrand d m w u+raySeriesError d m w u := by
  let θ := m+w*u
  let L := sectorLength d θ
  let s := (L:ℂ)^2
  let ell := ((log (L^2):ℝ):ℂ)
  let A := ((6*w/π:ℝ):ℂ)
  let T := ((tan θ:ℝ):ℂ)
  let D := finiteRadialProfile s ell A u
  let E := finiteAngularProfile s ell A T u
  let P := omittedRadialProfile L A u
  let Q := omittedAngularProfile L A T u
  let K := complexDirichlet (Fin.cases (contourDelta s ell A u) (modeDC s A u))
    (Fin.cases (contourAngularDelta s ell A u T) (modeEC s A u))
  have hL : 0<L := div_pos hd hc
  have hnL : ‖(L:ℂ)‖≤0.631 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL] using hR.le
  have hnA : ‖A‖≤2.2 := by simpa only [A,Complex.norm_real,Real.norm_eq_abs] using hA
  have htail := tails_continuousOn (B:=Set.Icc (0:ℝ) 1) (L:=fun _ => (L:ℂ)) (A:=fun _ => A)
    (u:=fun _ => u) (x:=id) continuousOn_const continuousOn_const continuousOn_const continuousOn_id
    (fun x hx => ⟨hnL,hnA,hx⟩)
  have hD : ContinuousOn D (Set.Icc 0 1) := by
    change ContinuousOn (fun x : ℝ => finiteRadialProfile s ell A u x) _
    unfold finiteRadialProfile
    fun_prop
  have hE : ContinuousOn E (Set.Icc 0 1) := by
    change ContinuousOn (fun x : ℝ => finiteAngularProfile s ell A T u x) _
    unfold finiteAngularProfile
    fun_prop
  have hP : ContinuousOn P (Set.Icc 0 1) := by
    apply ContinuousOn.add _ htail.2.1
    fun_prop
  have hQ : ContinuousOn Q (Set.Icc 0 1) := by
    apply ContinuousOn.add _ htail.2.2
    fun_prop
  have hDir : (sectorDirichlet d m w θ:ℂ)=K+energyRemainder D E P Q := by
    rw [sectorDirichlet_unit_ray d m w θ hL,←intervalIntegral.integral_ofReal]
    dsimp only
    calc
      _ = ∫ x in (0:ℝ)..1,((D x+P x)^2+(E x+Q x)^2)*(x:ℂ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro x hx
        have he := physical_profiles_cast hw hA hc hL hR hl hs hx.1 hx.2.le
        push_cast
        rw [←he.1,←he.2]
        push_cast
        rfl
      _ = _ := by rw [corrected_energy_integral hD hE hP hQ,finite_profile_integral]
  have hθ : (m:ℂ)+(w:ℂ)*(u:ℂ)=(θ:ℂ) := by dsimp [θ]; push_cast; rfl
  have hLen : (d:ℂ)/Complex.cos (θ:ℂ)=(L:ℂ) := by dsimp [L,sectorLength]; push_cast; rfl
  have hwA : 6*(w:ℂ)/(π:ℂ)=A := by dsimp [A]; push_cast; rfl
  have hLog : analyticLogRadius (d:ℂ) (θ:ℂ)=ell := logRadius_real hd hc
  have hTan : Complex.tan (θ:ℂ)=T := (Complex.ofReal_tan θ).symm
  have hF := (physical_trace_cast hL hl (((sq_lt_sq₀ hL.le (by norm_num)).mpr hR).trans (by norm_num)) hs).1
  have hpow : ell=2*((log L:ℝ):ℂ) := by dsimp only [ell]; rw [log_pow]; push_cast; ring
  have hlogterm : ((log L:ℝ):ℂ)/(2*(π:ℂ))=ell/(4*(π:ℂ)) := by
    rw [hpow]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring
  unfold contourIntegrand raySeriesError
  dsimp only
  rw [hθ,hLen,hLog,hTan,hwA]
  change ((π*L^4/8-L^2/2+log L/(2*π)-edgeTrace L*(L^2-1/π)-sectorDirichlet d m w θ/(2*π)-
    edgePressure*(L^2/2)-angleCoefficient:ℝ):ℂ) = (π:ℂ)*s^2/8-s/2+ell/(4*(π:ℂ))-
    finiteTraceC s ell*(s-(π:ℂ)⁻¹)-K/(2*(π:ℂ))-(edgePressure:ℂ)*s/2-(angleCoefficient:ℂ)+
    (-traceCorrection s*(s-(π:ℂ)⁻¹)-energyRemainder D E P Q/(2*(π:ℂ)))
  push_cast
  rw [hDir,hF,hlogterm]
  dsimp only [s]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

end SphericalLogEnergy.Sector
