/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RadialModes
import GaussError
import SectorBounds
import Calibration
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section

namespace SphericalLogEnergy.Sector
open Finset Real Polynomial MeasureTheory

/-- Coefficients of the truncated edge trace and twelve harmonic modes.
The interval certificate has separate enclosure obligations for these data. -/
structure FiniteModel where
  edgeCosine : ℝ[X]
  thetaFactors : ℝ[X]
  referenceDistanceSq : ℝ
  harmonic : Fin 12 → ℝ
  shift : ℝ
  alpha : ℝ
  beta : ℝ
  gamma : ℝ

def FiniteModel.cosine (P : FiniteModel) (s : ℝ) : ℝ :=
  P.edgeCosine.eval (s-P.referenceDistanceSq)

def FiniteModel.traceProduct (P : FiniteModel) (s : ℝ) : ℝ :=
  let c := P.cosine s
  c*P.thetaFactors.eval (c^2)

def FiniteModel.edgeTrace (P : FiniteModel) (s : ℝ) : ℝ :=
  -log (P.traceProduct s/P.traceProduct radiusSq) + π*(s-radiusSq)

def FiniteModel.edgeTraceSlope (P : FiniteModel) (s : ℝ) : ℝ :=
  let c := P.cosine s
  let c' := P.edgeCosine.derivative.eval (s-P.referenceDistanceSq)
  π - c'*(c⁻¹+2*c*P.thetaFactors.derivative.eval (c^2)/P.thetaFactors.eval (c^2))

set_option backward.isDefEq.respectTransparency false in
theorem FiniteModel.hasDerivAt_edgeTrace (P : FiniteModel) {s : ℝ}
    (hc : P.cosine s ≠ 0) (hθ : P.thetaFactors.eval ((P.cosine s)^2) ≠ 0)
    (hn : P.traceProduct radiusSq ≠ 0) :
    HasDerivAt P.edgeTrace (P.edgeTraceSlope s) s := by
  obtain ⟨hn₁, hn₂⟩ := mul_ne_zero_iff.mp hn
  have hC : HasDerivAt P.cosine (P.edgeCosine.derivative.eval (s-P.referenceDistanceSq)) s := by
    change HasDerivAt (fun x => P.edgeCosine.eval (x-P.referenceDistanceSq)) _ s
    simpa [Function.comp_def] using (P.edgeCosine.hasDerivAt (s-P.referenceDistanceSq)).comp s
      ((hasDerivAt_id s).sub_const P.referenceDistanceSq)
  have hG := hC.mul <| (P.thetaFactors.hasDerivAt ((P.cosine s)^2)).comp s (hC.pow 2)
  have hprod : P.traceProduct s ≠ 0 := mul_ne_zero hc hθ
  have hL := ((hG.div_const (P.traceProduct radiusSq)).log (div_ne_zero hprod hn)).neg
  have h := hL.add (((hasDerivAt_id s).sub_const radiusSq).const_mul π)
  apply h.congr_deriv
  dsimp [edgeTraceSlope, traceProduct]
  field_simp [hc,hθ,hn,hn₁,hn₂]
  <;> ring

def harmonicOrder (k : Fin 12) : ℕ := 6*(k.val+1)
def modeOrder (k : Fin 13) : ℕ := Fin.cases 2 harmonicOrder k

theorem modeOrder_pos (k : Fin 13) : 0 < modeOrder k := by
  refine Fin.cases (by decide) (fun i => ?_) k
  change 0 < 6*(i.val+1)
  omega

theorem Admissible.radial_length_bounds {d m w u : ℝ} (h : Admissible d m w) (hu : u ∈ Set.Icc (-1:ℝ) 1) :
    0 < cos (m+w*u) ∧ d ≤ d/cos (m+w*u) ∧ d/cos (m+w*u) ≤ clipRadius := by
  have hw := h.width
  have hm := h.midpoint
  have harg : |m+w*u| ≤ m+w := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hu.1 hw, mul_le_mul_of_nonneg_left hu.2 hw]
  have hc : cos (m+w) ≤ cos (m+w*u) := by
    rw [← Real.cos_abs (m+w*u)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [h.angle,pi_pos]) harg
  have hp : 0 < cos (m+w*u) := (cos_pos_of_mem_Ioo
    (show m+w ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],h.angle⟩)).trans_le hc
  have hd : 0 ≤ d := le_trans (by positivity) h.distance
  refine ⟨hp, (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hd (cos_le_one _)), ?_⟩
  exact (div_le_iff₀ hp).mpr (h.clipped.trans (mul_le_mul_of_nonneg_left hc (sqrt_nonneg _)))

theorem Admissible.node_radius {d m w : ℝ} (h : Admissible d m w) (i : Fin 96) :
    0 < (d/cos (m+w*Gauss.node i))^2 ∧ (d/cos (m+w*Gauss.node i))^2 ≤ radiusSq := by
  have ⟨hc,_,hR⟩ := h.radial_length_bounds (Gauss.node_in_unit_interval i)
  have hd : 0 < d := lt_of_lt_of_le (by positivity) h.distance
  rw [← clipRadius_sq]
  exact ⟨by positivity, pow_le_pow_left₀ (by positivity) hR 2⟩

structure Modes where
  radial : Fin 13 → ℝ
  angular : Fin 13 → ℝ

def FiniteModel.modes (P : FiniteModel) (d m w u : ℝ) : Modes :=
  let θ := m+w*u
  let s := (d/cos θ)^2
  let a := 6*w/π
  let phase (k : Fin 12) := ((k.val+1:ℕ):ℝ)*π*u
  let sign (k : Fin 12) := (-1:ℝ)^(k.val+1)
  let rn (k : Fin 12) := P.harmonic k*s^(3*(k.val+1))
  let D (k : Fin 12) := rn k*(sign k+a^2*(cos (phase k)-sign k))
  let E (k : Fin 12) := -a*harmonicOrder k*rn k*sin (phase k)
  let q := -log s/2 + π*s/2
  let delta := P.edgeTrace s - q - P.shift - ∑ k, D k
  let angularDelta := (2*s*P.edgeTraceSlope s+1-π*s -
      (∑ k, (harmonicOrder k:ℝ)*D k)-2*delta)*tan θ +
    a*∑ k, (harmonicOrder k:ℝ)*rn k*sin (phase k)
  ⟨Fin.cases delta D, Fin.cases angularDelta E⟩

def Modes.dirichlet (M : Modes) : ℝ := ∑ i, ∑ j,
  (((modeOrder i:ℝ)*M.radial i)*((modeOrder j:ℝ)*M.radial j)+M.angular i*M.angular j) /
  ((modeOrder i:ℝ)+modeOrder j)

theorem Modes.radial_identity (M : Modes) :
    (∫ x in (0:ℝ)..1,
      ((∑ i, radialMode (modeOrder i) (modeOrder i*M.radial i) x)^2 +
      (∑ i, radialMode (modeOrder i) (M.angular i) x)^2)*x) = M.dirichlet :=
  integrate_mode_sum modeOrder modeOrder_pos M.radial M.angular

def FiniteModel.integrand (P : FiniteModel) (d m w u : ℝ) : ℝ :=
  let s := (d / cos (m+w*u))^2
  π*s^2/8 - s/2 + log s/(4*π) - P.edgeTrace s*(s-π⁻¹) -
    (P.modes d m w u).dirichlet/(2*π) - P.alpha*s/2-P.beta

def FiniteModel.finiteAction (P : FiniteModel) (d m w : ℝ) : ℝ :=
  w*∑ i, Gauss.weight i*P.integrand d m w (Gauss.node i) - P.gamma

@[simp] theorem FiniteModel.finiteAction_zero_width (P : FiniteModel) (d m : ℝ) :
    P.finiteAction d m 0 = -P.gamma := by simp [finiteAction]

end SphericalLogEnergy.Sector
