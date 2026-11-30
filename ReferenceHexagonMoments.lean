/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReferenceHexagonFluxField
import ReferenceStationarityFlux

noncomputable section
namespace SphericalLogEnergy.Sector.ReferenceGreen
open Real Triangular Set MeasureTheory Stationarity

theorem top_flux {u : ℝ} (hu : u∈Icc (-1:ℝ) 1) :
    du conjugateAt (u,1)=width*(1-π*(lengthAt u)^2) := by
  have hp : (u,(1:ℝ))∈rectangle := ⟨hu,by constructor <;> norm_num⟩
  have h₀ := (facet_flux_pressure (bounds hp).1).1
  have h : lengthAt u*((slopeAt (u,1)).re+tan (angleAt u)*(slopeAt (u,1)).im)=
      -(lengthAt u^2-1/π)*π := by simpa only [slopeAt,radiusAt,one_mul,lengthAt] using h₀
  rw [(conjugate_partials hp).2]
  simp only [radiusAt,one_mul,Prod.fst,Prod.snd]
  have h' : lengthAt u*((slopeAt (u,1)).re+tan (angleAt u)*(slopeAt (u,1)).im)=1-π*(lengthAt u)^2 := by
    convert h using 1; field_simp [pi_ne_zero]; ring
  rw [←h']; ring

theorem bottom_flux {u : ℝ} (hu : u∈Icc (-1:ℝ) 1) : du conjugateAt (u,0)=0 := by
  have hp : (u,(0:ℝ))∈rectangle := ⟨hu,by constructor <;> norm_num⟩
  rw [(conjugate_partials hp).2]; simp [radiusAt]

theorem side_flux {u s : ℝ} (hu : u=1 ∨ u= -1) (hs : s∈Icc (0:ℝ) 1) :
    ds conjugateAt (u,s)=0 ∧ conjugateAt (u,s)=0 := by
  have hi : u∈Icc (-1:ℝ) 1 := by rcases hu with rfl|rfl <;> constructor <;> norm_num
  have hp : (u,s)∈rectangle := ⟨hi,hs⟩
  have ray : angleAt u=π/6 ∨ angleAt u= -(π/6) := by rcases hu with rfl|rfl <;> simp [angleAt,width]
  have hr := (bounds hp).2.2.2.2
  have hn : (slopeAt (u,s)).im=0 := ray_normal hr ray
  refine ⟨?_,imField_ray hr ray⟩
  rw [(conjugate_partials hp).1,hn,mul_zero]

theorem physical_green (D : ParameterRectangle → ℝ) (h : ∀ p∈rectangle, ContDiffAt ℝ ⊤ D p) :
    rectangleIntegral (fun p => ds D p*du conjugateAt p-du D p*ds conjugateAt p) =
      ∫ u in (-1:ℝ)..1, D (u,1)*(width*(1-π*(lengthAt u)^2)) := by
  rw [rectangle_green D conjugateAt h (fun _ hp => conjugate_smooth hp)]
  have st : (∫ s in (0:ℝ)..1,D (1,s)*ds conjugateAt (1,s)-D (-1,s)*ds conjugateAt (-1,s))=0 := by
    refine Eq.trans (intervalIntegral.integral_congr (g:=fun _ => 0) ?_) (by simp)
    intro s hs
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
    dsimp only
    rw [(side_flux (Or.inl rfl) hs).1,(side_flux (Or.inr rfl) hs).1]; ring
  rw [st,sub_zero]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hu
  dsimp only
  rw [top_flux hu,bottom_flux hu,mul_zero,sub_zero]

/-- Energy of the actual regular harmonic field equals its boundary pressure flux. -/
theorem regular_energy :
    rectangleIntegral (fun p => width*lengthAt p.1*radiusAt p*((slopeAt p).re^2+(slopeAt p).im^2)) =
      ∫ u in (-1:ℝ)..1, regularAt (u,1)*(width*(1-π*(lengthAt u)^2)) := by
  refine Eq.trans (rect_congr (G:=fun p => ds regularAt p*du conjugateAt p-du regularAt p*ds conjugateAt p) ?_)
    (physical_green regularAt (fun _ hp => regular_smooth hp))
  intro p hp
  rw [(regular_partials hp).1,(regular_partials hp).2,(conjugate_partials hp).1,(conjugate_partials hp).2]; ring

/-- The quadratic test recovers the radial first moment with the same boundary flux. -/
theorem radial_first_moment :
    rectangleIntegral (fun p => width*lengthAt p.1*radiusAt p^2*(slopeAt p).re) =
      ∫ u in (-1:ℝ)..1, radialMoment (u,1)*(width*(1-π*(lengthAt u)^2)) := by
  refine Eq.trans (rect_congr (G:=fun p => ds radialMoment p*du conjugateAt p-du radialMoment p*ds conjugateAt p) ?_)
    (physical_green radialMoment (fun _ hp => moment_smooth hp))
  intro p hp
  rw [(moment_partials hp).1,(moment_partials hp).2,(conjugate_partials hp).1,(conjugate_partials hp).2]; ring

end SphericalLogEnergy.Sector.ReferenceGreen
