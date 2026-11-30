/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EdgePhysicalRemainder

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Set Metric Filter Finset
open scoped Topology

private theorem real_true_cosine (s : ℝ) : ∃ a : ℝ, trueCosineC s=(a:ℂ) := by
  let t := (π/spacing)^2*(s-inradius^2)
  refine ⟨∑' n : ℕ,t^n/(2*n).factorial,?_⟩
  rw [Complex.ofReal_tsum]
  unfold trueCosineC cosineSum
  apply tsum_congr
  intro n
  unfold cosineTerm t
  push_cast
  rfl

private theorem real_deviation (n : ℕ) (v : ℝ) :
    thetaDeviation n v=((nome^(n+1)*(-2+nome^(n+1)+4*v^2):ℝ):ℂ) := by
  unfold thetaDeviation
  push_cast
  rfl

private theorem real_small_log {t : ℝ} (h : ‖(t:ℂ)‖≤1/2) :
    Complex.log (1+(t:ℂ))=(log (1+t):ℝ) := by
  have ht : |t|≤1/2 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using h
  have hp : 0≤1+t := by linarith [(abs_le.mp ht).1]
  simpa only [Complex.ofReal_add,Complex.ofReal_one] using (Complex.ofReal_log hp).symm

theorem real_edgeLogError {s : ℝ} (hl : 0.036≤s) (hu : s≤0.49) (hx : |s-inradius^2|≤0.23) :
    ((edgeLogError (s:ℂ)).re:ℂ)=edgeLogError (s:ℂ) := by
  obtain ⟨a,ha⟩ := real_true_cosine s
  let b := latticeModel.cosine s
  let v (i : ℕ) (y : ℝ) := nome^(i+1)*(-2+nome^(i+1)+4*y^2)
  let F (i : ℕ) := (v i a-v i b)/(1+v i b)
  have hb : finiteCosineC (s:ℂ)=(b:ℂ) := complex_cosine_real _
  have hs : ‖(s:ℂ)‖=s := by simp [abs_of_pos (by linarith : 0<s)]
  have he := error_inputs (s:=(s:ℂ)) (by rwa [hs]) (by rwa [hs])
    (by simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hx)
  rw [ha,hb] at he
  have hratio : ‖((a:ℂ)-b)/b‖≤1/2 := by
    rw [norm_div,div_le_iff₀ (by linarith only [he.2.1] : 0<‖(b:ℂ)‖)]
    linarith only [he.1,he.2.1]
  have H (i : ℕ) : factorCorrection i a b=(F i:ℂ) := by
    unfold factorCorrection F
    rw [real_deviation,real_deviation]
    dsimp only [v]
    push_cast
    rfl
  have hF (i : ℕ) : ‖(F i:ℂ)‖≤1/2 := by
    rw [←H]
    linarith only [factorCorrection_bound he.2.2.2 (he.2.2.1.trans (by norm_num)) i,he.1]
  have hV (i : ℕ) : ‖(v (i+8) a:ℂ)‖≤1/2 := by
    rw [show (v (i+8) a:ℂ)=thetaDeviation (i+8) (a:ℂ) from (real_deviation _ _).symm]
    exact thetaDeviation_small he.2.2.2 _
  have hdiv : ((a:ℂ)-b)/b=(((a-b)/b:ℝ):ℂ) := by push_cast; rfl
  rw [hdiv] at hratio
  let e := log (1+(a-b)/b)+(∑ i ∈ range 8,log (1+F i))+∑' i : ℕ,log (1+v (i+8) a)
  have h : edgeLogError (s:ℂ)=(e:ℂ) := by
    dsimp only [edgeLogError,productLogError,thetaLogTail,e]
    rw [ha,hb,hdiv,real_small_log hratio]
    simp only [H,fun i => real_small_log (hF i),real_deviation,Complex.ofReal_add,
      Complex.ofReal_sum,Complex.ofReal_tsum]
    congr 1
    apply tsum_congr
    intro i
    exact real_small_log (hV i)
  rw [h,Complex.ofReal_re]

theorem real_edgeLogError_deriv {s : ℝ} (hl : 0.036<s) (hu : s<0.49) (hx : |s-inradius^2|<0.23) :
    ((deriv edgeLogError (s:ℂ)).re:ℂ)=deriv edgeLogError (s:ℂ) := by
  have hs : ‖(s:ℂ)‖=s := by simp [abs_of_pos (by linarith : 0<s)]
  have hd := (edgeLogError_diff (s:=(s:ℂ)) (by rw [hs]; exact hl.le) (by rw [hs]; exact hu.le)
    (by simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hx.le)).hasDerivAt
  have he : (fun t : ℝ => (((edgeLogError (t:ℂ)).re:ℝ):ℂ)) =ᶠ[𝓝 s] (fun t : ℝ => edgeLogError (t:ℂ)) := by
    have hc : Continuous (fun t : ℝ => |t-inradius^2|) := by fun_prop
    filter_upwards [lt_mem_nhds hl,gt_mem_nhds hu,hc.continuousAt (gt_mem_nhds hx)] with t ha hb hq
    exact real_edgeLogError ha.le hb.le hq.le
  exact (hd.real_of_complex.ofReal_comp.congr_of_eventuallyEq he.symm).unique hd.comp_ofReal

end SphericalLogEnergy.Sector
