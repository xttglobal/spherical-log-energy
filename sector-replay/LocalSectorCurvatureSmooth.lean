/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteTraceDisk
import SectorCover
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace SectorJet
open SphericalLogEnergy SphericalLogEnergy.Sector Real Set

private theorem node_band {p : Fin 3 → ℝ} (hb : localBox.Contains (p 0) (p 1) (p 2))
    {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    cos (p 1+p 2*u)≠0 ∧ 0.036 ≤ (p 0/cos (p 1+p 2*u))^2 ∧ (p 0/cos (p 1+p 2*u))^2 ≤ 0.49 := by
  obtain ⟨dl,dh,ml,mh,wl,wh⟩ := hb
  norm_num [localBox] at dl dh ml mh wl wh
  let θ := p 1+p 2*u
  have angle : |θ| ≤ 0.53 := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg ml,abs_of_nonneg (by linarith : 0 ≤ p 2)]
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mpr hu) (by linarith : 0≤p 2)]
  have θsq := (sq_le_sq₀ (abs_nonneg θ) (by norm_num : 0≤(0.53:ℝ))).mpr angle
  rw [sq_abs] at θsq
  have coslo : 0.85 ≤ cos θ := by nlinarith only [θsq,Real.one_sub_sq_div_two_le_cos (x:=θ)]
  have cp : 0<cos θ := by linarith
  have llo : 0.5 ≤ p 0/cos θ := (le_div_iff₀ cp).mpr (by nlinarith [cos_le_one θ])
  have lhi : p 0/cos θ ≤ 0.7 := (div_le_iff₀ cp).mpr (by linarith)
  exact ⟨cp.ne',by nlinarith [sq_nonneg (p 0/cos θ-0.5)],
    by nlinarith [mul_nonneg (sub_nonneg.mpr lhi) (show 0≤0.7+p 0/cos θ by linarith)]⟩

private theorem factors_nonzero {s : ℝ} (lo : 0.036 ≤ s) (hi : s ≤ 0.49) :
    latticeModel.cosine s ≠ 0 ∧ latticeModel.thetaFactors.eval ((latticeModel.cosine s)^2) ≠ 0 := by
  have hn : ‖(s:ℂ)‖=s := by simp [abs_of_pos (by linarith : 0<s)]
  obtain ⟨hc,_,ht,_⟩ := cosine_theta_band (s:=(s:ℂ)) (by rwa [hn]) (by rwa [hn])
  rw [complex_cosine_real] at hc ht
  rw [←Complex.ofReal_pow,finiteThetaC_real,Complex.ofReal_re] at ht
  exact ⟨fun he => by norm_num [he] at hc,ne_of_gt (by change 0<thetaPolynomial.eval _; linarith only [ht])⟩

private theorem poly_smooth (P : Polynomial ℝ) : ContDiff ℝ 2 P.eval := by
  simpa only [Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id] using (P.contDiff_aeval (𝕜:=ℝ) 2)

private theorem edge_smooth {s : ℝ} (h : latticeModel.cosine s ≠ 0)
    (k : latticeModel.thetaFactors.eval ((latticeModel.cosine s)^2) ≠ 0) :
    ContDiffAt ℝ 2 latticeModel.edgeTrace s ∧ ContDiffAt ℝ 2 latticeModel.edgeTraceSlope s := by
  let P := latticeModel
  have c : ContDiff ℝ 2 P.cosine := (poly_smooth P.edgeCosine).comp (contDiff_id.sub contDiff_const)
  have th : ContDiff ℝ 2 (fun r => P.thetaFactors.eval (P.cosine r^2)) := (poly_smooth P.thetaFactors).comp (c.pow 2)
  have dc := (poly_smooth P.edgeCosine.derivative).comp (contDiff_id.sub (contDiff_const (c:=P.referenceDistanceSq)))
  have dt := (poly_smooth P.thetaFactors.derivative).comp (c.pow 2)
  have den := factors_nonzero (s:=radiusSq) (by linarith [radiusSq_bounds.1]) (by linarith [radiusSq_bounds.2])
  have n : P.traceProduct radiusSq ≠ 0 := mul_ne_zero den.1 den.2
  have ps : ContDiff ℝ 2 P.traceProduct := c.mul th
  have pn : P.traceProduct s ≠ 0 := mul_ne_zero h k
  constructor
  · exact (((ps.contDiffAt.div_const (P.traceProduct radiusSq)).log (div_ne_zero pn n)).neg).add
      (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
  · exact contDiffAt_const.sub (dc.contDiffAt.mul ((c.contDiffAt.inv h).add
      (((contDiffAt_const.mul c.contDiffAt).mul dt.contDiffAt).div th.contDiffAt k)))

private theorem node_smooth {p : Fin 3 → ℝ} (hb : localBox.Contains (p 0) (p 1) (p 2))
    {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ => latticeModel.integrand (q 0) (q 1) (q 2) u) p := by
  let θ := fun q : Fin 3 → ℝ => q 1+q 2*u
  let s := fun q : Fin 3 → ℝ => (q 0/cos (θ q))^2
  have ⟨cn,lo,hi⟩ := node_band hb hu
  have ang : ContDiff ℝ 2 θ := by unfold θ; fun_prop
  have sm : ContDiffAt ℝ 2 s p := by unfold s; fun_prop (disch:=exact cn)
  have sn : s p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<0.036) lo)
  have eg := factors_nonzero lo hi
  have ⟨e,k⟩ := edge_smooth eg.1 eg.2
  have e' : ContDiffAt ℝ 2 (fun q => latticeModel.edgeTrace (s q)) p := e.comp p (f:=s) sm
  have k' : ContDiffAt ℝ 2 (fun q => latticeModel.edgeTraceSlope (s q)) p := k.comp p (f:=s) sm
  have lg := sm.log sn
  have tg : ContDiffAt ℝ 2 (fun q => tan (θ q)) p := by
    simp only [tan_eq_sin_div_cos]; exact ang.sin.contDiffAt.div ang.cos.contDiffAt cn
  have hsdef (q : Fin 3 → ℝ) : (q 0/cos (q 1+q 2*u))^2=s q := rfl
  have htdef (q : Fin 3 → ℝ) : q 1+q 2*u=θ q := rfl
  let P := latticeModel
  have modes (j : Fin 13) :
      ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ => (P.modes (q 0) (q 1) (q 2) u).radial j) p ∧
      ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ => (P.modes (q 0) (q 1) (q 2) u).angular j) p := by
    refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [FiniteModel.modes,Fin.cases_zero,Fin.cases_succ] <;>
      simp only [hsdef,htdef] <;> constructor <;> fun_prop (disch:=first | exact cn | exact sn)
  have energy : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ => (P.modes (q 0) (q 1) (q 2) u).dirichlet) p := by
    unfold Modes.dirichlet
    apply ContDiffAt.sum; intro i _
    apply ContDiffAt.sum; intro j _
    exact ((((contDiffAt_const.mul (modes i).1).mul (contDiffAt_const.mul (modes j).1)).add
      ((modes i).2.mul (modes j).2)).div_const _)
  unfold FiniteModel.integrand
  simp only [hsdef,htdef]
  fun_prop (disch:=assumption)

theorem local_finiteAction_contDiff {p : Fin 3 → ℝ} (hb : localBox.Contains (p 0) (p 1) (p 2)) :
    ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ => latticeModel.finiteAction (q 0) (q 1) (q 2)) p := by
  unfold FiniteModel.finiteAction
  have H (i : Fin 96) := node_smooth hb (Gauss.node_in_unit_interval i)
  fun_prop (disch:=exact H _)

end SectorJet
