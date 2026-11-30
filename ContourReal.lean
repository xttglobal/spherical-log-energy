/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ContourIntegrand

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset

private theorem real_band {s : ℝ} (hl : 0.036≤s) (hu : s≤0.49) :
    0<latticeModel.cosine s ∧ 0<thetaPolynomial.eval ((latticeModel.cosine s)^2) := by
  have hp : 0<s := by linarith
  have hnorm : ‖(s:ℂ)‖ = s := by simp [abs_of_pos hp]
  have hq := (cosine_quotient_bound (s:=(s:ℂ)) (by rwa [hnorm]) (by rwa [hnorm])).1
  have ht := (cosine_theta_band (s:=(s:ℂ)) (by rwa [hnorm]) (by rwa [hnorm])).2.2.1
  rw [complex_cosine_real,← Complex.ofReal_div,Complex.ofReal_re,le_div_iff₀ hp] at hq
  rw [complex_cosine_real,← Complex.ofReal_pow,finiteThetaC_real,Complex.ofReal_re] at ht
  exact ⟨by linarith,by linarith⟩

private theorem primitive_real {s : ℝ} (hl : 0.036≤s) (hu : s≤0.49) :
    finiteTracePrimitive (s:ℂ) (log s:ℝ) = (log (latticeModel.traceProduct s):ℝ) := by
  obtain ⟨hc,ht⟩ := real_band hl hu
  have hp : 0<s := by linarith
  change _ = ((log (latticeModel.cosine s*thetaPolynomial.eval ((latticeModel.cosine s)^2)):ℝ):ℂ)
  rw [log_mul hc.ne' ht.ne',finiteTracePrimitive,complex_cosine_real,← Complex.ofReal_div,
    ← Complex.ofReal_pow,finiteThetaC_real,← Complex.ofReal_log (div_pos hc hp).le,
    ← Complex.ofReal_log ht.le,log_div hc.ne' hp.ne']
  push_cast; ring

theorem finiteTraceC_real {s : ℝ} (hl : 0.036≤s) (hu : s≤0.49) :
    finiteTraceC (s:ℂ) (log s:ℝ) = (latticeModel.edgeTrace s:ℝ) := by
  have hR : 0.036≤radiusSq := by linarith [radiusSq_bounds.1]
  have hR' : radiusSq≤0.49 := by linarith [radiusSq_bounds.2]
  have pos {v : ℝ} (l : 0.036≤v) (u : v≤0.49) : 0 < latticeModel.traceProduct v :=
    mul_pos (real_band l u).1 (real_band l u).2
  rw [finiteTraceC,primitive_real hl hu,primitive_real hR hR',FiniteModel.edgeTrace,
    log_div (pos hl hu).ne' (pos hR hR').ne']
  push_cast; ring

theorem finiteTraceSlopeC_real (s : ℝ) :
    finiteTraceSlopeC (s:ℂ) = (latticeModel.edgeTraceSlope s:ℝ) := by
  simp only [finiteTraceSlopeC,FiniteModel.edgeTraceSlope,complex_cosine_real,← Complex.ofReal_pow,
    finiteCosineDerivC_real,finiteThetaDerivC_real,finiteThetaC_real]
  push_cast
  rfl

theorem logRadius_real {d θ : ℝ} (hd : 0<d) (hc : 0<cos θ) :
    analyticLogRadius (d:ℂ) (θ:ℂ) = (log ((d/cos θ)^2):ℝ) := by
  rw [analyticLogRadius,← Complex.ofReal_cos,← Complex.ofReal_log hd.le,← Complex.ofReal_log hc.le,
    Real.log_pow,Real.log_div hd.ne' hc.ne']
  push_cast; ring

private theorem real_D (s A u : ℝ) (k : Fin 12) :
    modeDC (s:ℂ) (A:ℂ) (u:ℂ) k =
    (latticeModel.harmonic k*s^(3*(k.val+1))*((-1:ℝ)^(k.val+1)+A^2*(cos (((k.val+1:ℕ):ℝ)*π*u)-(-1:ℝ)^(k.val+1))):ℝ) := by
  simp only [modeDC,nodeRadialC,angularSignC,nodePhaseC,latticeModel]
  push_cast
  rfl

private theorem real_E (s A u : ℝ) (k : Fin 12) :
    modeEC (s:ℂ) (A:ℂ) (u:ℂ) k =
    (-A*harmonicOrder k*(latticeModel.harmonic k*s^(3*(k.val+1)))*sin (((k.val+1:ℕ):ℝ)*π*u):ℝ) := by
  simp only [modeEC,nodeRadialC,nodePhaseC,latticeModel]
  push_cast
  rfl

private theorem dirichlet_real (M : Modes) :
    complexDirichlet (fun i => (M.radial i:ℂ)) (fun i => (M.angular i:ℂ)) = (M.dirichlet:ℝ) := by
  simp only [complexDirichlet,Modes.dirichlet,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_natCast]

theorem contourIntegrand_real {d m w u : ℝ} (hd : 0<d) (hc : 0<cos (m+w*u))
    (hl : 0.036≤(d/cos (m+w*u))^2) (hu : (d/cos (m+w*u))^2≤0.49) :
    contourIntegrand d m w u = (latticeModel.integrand d m w u:ℝ) := by
  let θ := m+w*u
  let s := (d/cos θ)^2
  let A := 6*w/π
  let ell := log s
  let D (k : Fin 12) := latticeModel.harmonic k*s^(3*(k.val+1))*
    ((-1:ℝ)^(k.val+1)+A^2*(cos (((k.val+1:ℕ):ℝ)*π*u)-(-1:ℝ)^(k.val+1)))
  let E (k : Fin 12) := -A*harmonicOrder k*(latticeModel.harmonic k*s^(3*(k.val+1)))*
    sin (((k.val+1:ℕ):ℝ)*π*u)
  let δ := latticeModel.edgeTrace s-(-ell/2+π*s/2)-coreShift-∑ k,D k
  let B := (2*s*latticeModel.edgeTraceSlope s+1-π*s-(∑ k,(harmonicOrder k:ℝ)*D k)-2*δ)*tan θ-∑ k,E k
  have hD (k : Fin 12) : modeDC (s:ℂ) (A:ℂ) (u:ℂ) k = (D k:ℂ) := real_D s A u k
  have hE (k : Fin 12) : modeEC (s:ℂ) (A:ℂ) (u:ℂ) k = (E k:ℂ) := real_E s A u k
  have hF : finiteTraceC (s:ℂ) (ell:ℂ)=(latticeModel.edgeTrace s:ℂ) := finiteTraceC_real (s:=s) hl hu
  have hδ : contourDelta (s:ℂ) (ell:ℂ) (A:ℂ) (u:ℂ) = (δ:ℂ) := by
    rw [contourDelta,hF]
    simp only [hD]
    dsimp only [δ]; push_cast; rfl
  have hB : contourAngularDelta (s:ℂ) (ell:ℂ) (A:ℂ) (u:ℂ) (tan θ:ℝ) = (B:ℂ) := by
    simp only [contourAngularDelta,hδ,hD,hE,finiteTraceSlopeC_real]
    dsimp only [B]; push_cast; rfl
  have hM : (latticeModel.modes d m w u).angular 0 = B := by
    let G (k : Fin 12) := (harmonicOrder k:ℝ)*(latticeModel.harmonic k*s^(3*(k.val+1)))*
      sin (((k.val+1:ℕ):ℝ)*π*u)
    have hG (k : Fin 12) : E k=(-A)*G k := by dsimp [E,G]; ring
    change (2*s*latticeModel.edgeTraceSlope s+1-π*s-(∑ k,(harmonicOrder k:ℝ)*D k)-2*δ)*tan θ+
      A*(∑ k,G k)=B
    dsimp only [B]
    simp_rw [hG]
    rw [←mul_sum]
    ring
  have hrad : (fun i : Fin 13 => (Fin.cases (δ:ℂ) (fun k => (D k:ℂ)) i)) =
      fun i => ((latticeModel.modes d m w u).radial i:ℂ) := by funext i; refine Fin.cases ?_ (fun k => ?_) i <;> rfl
  have hang : (fun i : Fin 13 => (Fin.cases (B:ℂ) (fun k => (E k:ℂ)) i)) =
      fun i => ((latticeModel.modes d m w u).angular i:ℂ) := by
    funext i; refine Fin.cases ?_ (fun k => ?_) i
    · exact congrArg Complex.ofReal hM.symm
    · rfl
  have ht : (m:ℂ)+(w:ℂ)*(u:ℂ) = (θ:ℂ) := by dsimp [θ]; push_cast; rfl
  have hs : ((d:ℂ)/Complex.cos (θ:ℂ))^2 = (s:ℂ) := by dsimp [s]; push_cast; rfl
  have hA : 6*(w:ℂ)/(π:ℂ) = (A:ℂ) := by dsimp [A]; push_cast; rfl
  have hlog : analyticLogRadius (d:ℂ) (θ:ℂ)=(ell:ℂ) := logRadius_real hd hc
  have hDfun := funext hD
  have hEfun := funext hE
  unfold contourIntegrand
  dsimp only
  rw [ht,hs,hA,hlog,←Complex.ofReal_tan,hδ,hB,hDfun,hEfun,hrad,hang,dirichlet_real,hF]
  dsimp only [FiniteModel.integrand,s,θ,ell]
  push_cast
  rfl

end SphericalLogEnergy.Sector
