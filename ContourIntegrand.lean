/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ComplexModes
import PressureCalibration
import CoarseTrialBounds

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset

def contourDelta (s ell A u : ℂ) := finiteTraceC s ell-(-ell/2+(π:ℂ)*s/2)-
  (coreShift:ℂ)-∑ k,modeDC s A u k

def contourAngularDelta (s ell A u tanθ : ℂ) :=
  (2*s*finiteTraceSlopeC s+1-(π:ℂ)*s-(∑ k,(harmonicOrder k:ℂ)*modeDC s A u k)-
    2*contourDelta s ell A u)*tanθ-∑ k,modeEC s A u k

def complexDirichlet (D E : Fin 13 → ℂ) := ∑ i,∑ j,
  (((modeOrder i:ℂ)*D i)*((modeOrder j:ℂ)*D j)+E i*E j)/((modeOrder i:ℂ)+modeOrder j)

def contourIntegrand (d m w u : ℂ) :=
  let θ := m+w*u
  let s := (d/Complex.cos θ)^2
  let ell := analyticLogRadius d θ
  let A := 6*w/(π:ℂ)
  let D := Fin.cases (contourDelta s ell A u) (modeDC s A u)
  let E := Fin.cases (contourAngularDelta s ell A u (Complex.tan θ)) (modeEC s A u)
  (π:ℂ)*s^2/8-s/2+ell/(4*(π:ℂ))-finiteTraceC s ell*(s-(π:ℂ)⁻¹)-
    complexDirichlet D E/(2*(π:ℂ))-(edgePressure:ℂ)*s/2-(angleCoefficient:ℂ)

theorem dirichlet_complex_bound (D E : Fin 13 → ℂ) :
    ‖complexDirichlet D E‖ ≤
      ((∑ i,(modeOrder i:ℝ)*‖D i‖)^2+(∑ i,‖E i‖)^2)/4 := by
  let a (i : Fin 13) := (modeOrder i:ℝ)*‖D i‖
  let b (i : Fin 13) := ‖E i‖
  have hp (k : Fin 13) : 2 ≤ modeOrder k := by
    refine Fin.cases (by decide) (fun j => ?_) k
    change 2 ≤ 6*(j.val+1); omega
  have H (i j : Fin 13) :
      ‖(((modeOrder i:ℂ)*D i)*((modeOrder j:ℂ)*D j)+E i*E j)/((modeOrder i:ℂ)+modeOrder j)‖ ≤
      (a i*a j+b i*b j)/4 := by
    have h₀ : (4:ℝ) ≤ (modeOrder i:ℝ)+modeOrder j := by exact_mod_cast (show 4≤modeOrder i+modeOrder j by have := hp i; have := hp j; omega)
    have he : ((modeOrder i:ℂ)+modeOrder j) = ((modeOrder i+modeOrder j:ℕ):ℂ) := by push_cast; rfl
    rw [norm_div,he,Complex.norm_natCast,Nat.cast_add]
    apply div_le_div₀ (by dsimp [a,b]; positivity) _ (by norm_num) h₀
    apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_natCast,a,b,le_refl]
  apply (norm_sum_le ..).trans
  apply le_trans (sum_le_sum (fun i _ => (norm_sum_le ..).trans (sum_le_sum (fun j _ => H i j)))) (le_of_eq ?_)
  change (∑ i,∑ j,(a i*a j+b i*b j)/4) = ((∑ i,a i)^2+(∑ i,b i)^2)/4
  simp only [←sum_div,sum_add_distrib,←mul_sum,←sum_mul,sq]

theorem contour_coefficients : |edgePressure| ≤ 0.05 ∧ |angleCoefficient| ≤ 0.202 := by
  have h := physicalCalibrationEnclosures
  obtain ⟨a,b⟩ := h.alpha
  obtain ⟨c,d⟩ := h.beta
  norm_num [Archive.alphaBounds,Archive.betaBounds] at a b c d
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem contour_delta_bound {s ell A u : ℂ} (hl : 0.036≤‖s‖) (hu : ‖s‖≤0.49) (he : ‖ell‖≤26)
    (hA : ‖A‖≤2.2) (hU : |u.im|≤69/260) : ‖contourDelta s ell A u‖ ≤ 94 := by
  have hd := (complex_mode_bounds hu hA hU).1
  have hs : ‖∑ k, modeDC s A u k‖ ≤ 12 := by
    apply (norm_sum_le ..).trans
    apply le_trans (sum_le_sum (fun k _ => le_mul_of_one_le_left (norm_nonneg _) ?_)) hd
    exact_mod_cast (show 1 ≤ harmonicOrder _ by unfold harmonicOrder; omega)
  have hq := norm_add_le (-ell/2) ((π:ℂ)*s/2)
  simp only [norm_div,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos] at hq
  norm_num at hq
  have hp := mul_le_mul pi_lt_d2.le hu (norm_nonneg _) (by norm_num)
  let F := finiteTraceC s ell
  let Q := -ell/2+(π:ℂ)*s/2
  have hc : ‖(coreShift:ℂ)‖ ≤ 2 := by simpa using coarse_coreShift
  have h := norm_sub_le (F-Q) (coreShift:ℂ)
  apply (norm_sub_le ..).trans
  change ‖F-Q-(coreShift:ℂ)‖+‖∑ k,modeDC s A u k‖ ≤ 94
  linarith only [h,norm_sub_le F Q,traceC_bound hl hu he,hq,he,hp,hs,hc]

theorem contour_angular_bound {s ell A u T : ℂ} (hl : 0.036≤‖s‖) (hu : ‖s‖≤0.49) (he : ‖ell‖≤26)
    (hA : ‖A‖≤2.2) (hU : |u.im|≤69/260) (hT : ‖T‖≤4) : ‖contourAngularDelta s ell A u T‖ ≤ 2200 := by
  obtain ⟨hd,hb⟩ := complex_mode_bounds hu hA hU
  have hD : ‖∑ k,(harmonicOrder k:ℂ)*modeDC s A u k‖ ≤ 12 := by
    apply (norm_sum_le ..).trans
    simpa only [norm_mul,Complex.norm_natCast] using hd
  have hE := (norm_sum_le ..).trans hb
  have hF := traceSlopeC_bound hl hu
  have hδ := contour_delta_bound hl hu he hA hU
  let v := 2*s*finiteTraceSlopeC s
  let p := (π:ℂ)*s
  let D := ∑ k,(harmonicOrder k:ℂ)*modeDC s A u k
  let e := 2*contourDelta s ell A u
  have hv : ‖v‖ ≤ 343 := by
    simp only [v,norm_mul]; norm_num
    nlinarith only [mul_le_mul hu hF (norm_nonneg _) (by norm_num)]
  have hp : ‖p‖ ≤ 2 := by
    simp only [p,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
    nlinarith only [mul_le_mul pi_lt_d2.le hu (norm_nonneg _) (by norm_num)]
  have h₂ : ‖e‖ ≤ 188 := by simp only [e,norm_mul]; norm_num; linarith
  have ha : ‖v+1-p-D-e‖ ≤ 546 := by
    have h := norm_add_le v (1:ℂ); rw [norm_one] at h
    linarith only [h,norm_sub_le (v+1) p,norm_sub_le (v+1-p) D,norm_sub_le (v+1-p-D) e,hv,hp,hD,h₂]
  change ‖(v+1-p-D-e)*T-∑ k,modeEC s A u k‖ ≤ _
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  linarith only [mul_le_mul ha hT (norm_nonneg _) (by norm_num),hE]

end SphericalLogEnergy.Sector
