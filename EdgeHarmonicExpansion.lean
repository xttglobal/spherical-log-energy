/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ThetaHarmonicExpansion
import HarmonicGradient
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset Metric Set Filter Topology

def harmonicField (z : ℂ) := ∑' k,complexHarmonicTerm k z
def edgeCoordinate (t : ℝ) : ℂ := ⟨inradius,t⟩

private theorem clip_pos : 0 < clipRadius := by unfold clipRadius radiusSq; positivity
private theorem inr_pos : 0 < inradius := by unfold inradius spacing; positivity

private theorem clip_lt_spacing : clipRadius < spacing := by
  have hs : 0 < spacing := by unfold spacing; positivity
  by_contra! h
  have h₁ : 1 ≤ clipRadius/spacing := (one_le_div hs).mpr h
  have h₂ := one_le_pow₀ (n:=6) h₁
  rw [clip_spacing_ratio] at h₂
  norm_num at h₂

theorem complexHarmonic_summable {z : ℂ} (hz : ‖z‖ ≤ clipRadius) :
    Summable (fun k => complexHarmonicTerm k z) := by
  have hg := (summable_nat_add_iff (f:=fun k : ℕ => (1/27:ℝ)^k) 1).mpr
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  apply Summable.of_norm_bounded (hg.mul_left 26)
  intro k
  have h := weighted_harmonic_bound k (norm_nonneg z) hz
  let n := 6*(k+1)
  change |(n:ℝ)*latticeHarmonic n*‖z‖^n| ≤ _ at h
  rw [mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg z) _)] at h
  have hn : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  simp only [complexHarmonicTerm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact (le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg z) _)) hn).trans h

theorem thetaPotential_in_clip {z : ℂ} (hz : ‖z‖ ≤ clipRadius) (hn : z ≠ 0) :
    thetaPotential z = etaConstant-log ‖z‖+π*‖z‖^2/2+(harmonicField z).re := by
  let ix (k : ℕ) := 6*(k+1)
  have hi : Function.Injective ix := by intro a b h; dsimp [ix] at h; omega
  have ho (n : ℕ) (h : n ∉ Set.range ix) : (harmonicSum n/(n:ℂ)*z^n).re = 0 := by
    by_cases he : n = 0
    · simp [he]
    have hd : ¬ 6 ∣ n := by
      rintro ⟨m,rfl⟩
      exact h ⟨m-1,by dsimp [ix]; omega⟩
    simp [harmonicSum_vanishes hd]
  have hb : z ∈ ball 0 spacing := by simpa [mem_ball_iff_norm] using hz.trans_lt clip_lt_spacing
  have h := ((hi.hasSum_iff ho).mpr (thetaPotential_harmonic_series hb hn)).tsum_eq
  have he (n : ℕ) : harmonicSum n/(n:ℂ) = (latticeHarmonic n:ℂ) := by
    change _ = (((harmonicSum n).re/(n:ℝ):ℝ):ℂ)
    rw [Complex.ofReal_div,Complex.conj_eq_iff_re.mp (harmonicSum_real n),Complex.ofReal_natCast]
  change (∑' k : ℕ, (harmonicSum (ix k)/((ix k):ℂ)*z^(ix k)).re) = _ at h
  simp_rw [he] at h
  rw [harmonicField,Complex.re_tsum (complexHarmonic_summable hz)]
  change _ = _+(∑' k : ℕ,((latticeHarmonic (ix k):ℂ)*z^(ix k)).re)
  linarith

theorem edgeCoordinate_sq (t : ℝ) : ‖edgeCoordinate t‖^2 = inradius^2+t^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [edgeCoordinate,sq]

private theorem edge_radius : inradius^2 = 3*clipRadius^2/4 := by
  rw [inradius,spacing,div_pow,Real.sq_sqrt (by positivity),clipRadius_sq,radiusSq]
  ring

theorem edgeCoordinate_lt_clip {t : ℝ} (ht : |t| < clipRadius/2) : ‖edgeCoordinate t‖ < clipRadius := by
  have h := (sq_lt_sq₀ (abs_nonneg t) (by linarith [clip_pos] : 0 ≤ clipRadius/2)).mpr ht
  rw [sq_abs] at h
  nlinarith [edgeCoordinate_sq t,edge_radius,clip_pos,norm_nonneg (edgeCoordinate t)]

theorem referenceEdge_series {t : ℝ} (ht : ‖edgeCoordinate t‖ ≤ clipRadius) :
    referenceEdge t = -log (inradius^2+t^2)/2+π*(inradius^2+t^2)/2+coreShift+
      (harmonicField (edgeCoordinate t)).re := by
  have hn : edgeCoordinate t ≠ 0 := by
    intro h
    exact inr_pos.ne' (congrArg Complex.re h)
  have hh := thetaPotential_in_clip ht hn
  change thetaPotential (edgeCoordinate t)-vertexValue = _
  rw [hh,← edgeCoordinate_sq,log_pow,coreShift]
  ring

private theorem edge_coordinate_eq (t : ℝ) : (inradius:ℂ)+(t:ℂ)*Complex.I = edgeCoordinate t := by
  apply Complex.ext <;> simp [edgeCoordinate]

theorem edgeHarmonic_derivative {t : ℝ} (ht : ‖edgeCoordinate t‖ < clipRadius) :
    HasDerivAt (fun u : ℝ => (harmonicField (edgeCoordinate u)).re)
      (((∑' k,complexHarmonicDerivative k (edgeCoordinate t))*Complex.I).re) t := by
  let g (u : ℂ) := (inradius:ℂ)+u*Complex.I
  have hg : HasDerivAt g Complex.I (t:ℂ) := by
    simpa [g] using (((hasDerivAt_id (t:ℂ)).mul_const Complex.I).const_add (inradius:ℂ))
  have h := complexHarmonic_hasDerivAt (z:=g t) (by simpa [g,edge_coordinate_eq] using ht)
  have hc := (h.comp _ hg).real_of_complex
  simpa [Function.comp_def,g,edge_coordinate_eq,harmonicField] using hc

theorem referenceEdge_derivative {t : ℝ} (ht : |t| < clipRadius/2) :
    deriv referenceEdge t = π*t-t/(inradius^2+t^2)+
      (((∑' k,complexHarmonicDerivative k (edgeCoordinate t))*Complex.I).re) := by
  have he : referenceEdge =ᶠ[𝓝 t] (fun u => -log (inradius^2+u^2)/2+π*(inradius^2+u^2)/2+coreShift+
      (harmonicField (edgeCoordinate u)).re) := by
    filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)] with u hu
    exact referenceEdge_series (edgeCoordinate_lt_clip hu).le
  have hd : HasDerivAt (fun s : ℝ => inradius^2+s^2) (2*t) t := by
    simpa [Pi.add_def] using ((hasDerivAt_pow 2 t).const_add (inradius^2))
  have hlog := hd.log (show inradius^2+t^2 ≠ 0 by positivity [inr_pos])
  have h := (((hlog.neg.div_const 2).add ((hd.const_mul π).div_const 2)).add_const coreShift).add
    (edgeHarmonic_derivative (edgeCoordinate_lt_clip ht))
  rw [he.deriv_eq]
  convert h.deriv using 1 <;> first | rfl | ring

theorem edge_derivative_truncation {t : ℝ} (ht : |t| < clipRadius/2) :
    |deriv referenceEdge t-(π*t-t/(inradius^2+t^2)+
      (((∑ k ∈ range 12,complexHarmonicDerivative k (edgeCoordinate t))*Complex.I).re))| ≤ 1.08/10^17 := by
  rw [referenceEdge_derivative ht,add_sub_add_left_eq_sub,← Complex.sub_re,← sub_mul]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_I,mul_one]
  exact complexHarmonic_derivative_tail (edgeCoordinate_lt_clip ht).le

end SphericalLogEnergy.Sector
