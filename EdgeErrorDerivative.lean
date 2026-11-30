/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EdgeLogRemainder
import InteriorParameterDisk
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset Metric Set

private theorem diff_cosine_sum : Differentiable ℂ cosineSum := by
  intro z
  let M := ‖z‖+1
  have h := Complex.differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial M)
    (F:=cosineTerm) (U:=ball 0 M) (fun n => by unfold cosineTerm; fun_prop) isOpen_ball (by
      intro n v hv
      have hh : ‖v‖≤M := (show ‖v‖<M by simpa [mem_ball] using hv).le
      rw [cosineTerm,norm_div,norm_pow,Complex.norm_natCast]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hh n) (by positivity)
        (by exact_mod_cast Nat.factorial_le (show n≤2*n by omega)))
  exact h.differentiableAt (isOpen_ball.mem_nhds (by simp [M,mem_ball]))

private theorem thetaLogTail_diff {a : ℂ} (ha : ‖a‖<2.25) : DifferentiableAt ℂ thetaLogTail a := by
  let B : Set ℂ := ball 0 2.25
  have h := Complex.differentiableOn_tsum_of_summable_norm thetaLogTail_majorant_sum.summable
    (F:=fun n z => Complex.log (1+thetaDeviation (n+8) z)) (U:=B) (fun n z hz => by
      have hd : DifferentiableAt ℂ (fun t => 1+thetaDeviation (n+8) t) z := by unfold thetaDeviation; fun_prop
      exact (hd.clog (Complex.mem_slitPlane_of_norm_lt_one ((thetaDeviation_small
        (show ‖z‖<2.25 by simpa [B,mem_ball] using hz).le _).trans_lt (by norm_num)))).differentiableWithinAt)
    isOpen_ball (fun n z hz => thetaLogTail_term_majorant (show ‖z‖<2.25 by simpa [B,mem_ball] using hz).le n)
  exact h.differentiableAt (isOpen_ball.mem_nhds (by simpa [B,mem_ball] using ha))

theorem edgeLogError_diff {s : ℂ} (hl : 0.036 ≤ ‖s‖) (hu : ‖s‖ ≤ 0.49)
    (hx : ‖s-((inradius^2:ℝ):ℂ)‖ ≤ 0.23) : DifferentiableAt ℂ edgeLogError s := by
  let a := trueCosineC
  let b := finiteCosineC
  obtain ⟨he,h0,h1,h2⟩ := error_inputs hl hu hx
  have ha : ‖a s‖ < 2.25 := by linarith only [norm_sub_norm_le (a s) (b s),he,h1]
  have hb : ‖b s‖ ≤ 2.25 := h1.trans (by norm_num)
  have hbpos : 0<‖b s‖ := by linarith only [h0]
  have hda : DifferentiableAt ℂ a s := by
    change DifferentiableAt ℂ (fun t => cosineSum (((π/spacing:ℝ):ℂ)^2*(t-((inradius^2:ℝ):ℂ)))) s
    apply (diff_cosine_sum _).comp s
    fun_prop
  have hdb : DifferentiableAt ℂ b s := by unfold b finiteCosineC; fun_prop
  have hdiv : ‖(a s-b s)/b s‖ < 1 := by
    rw [norm_div,div_lt_iff₀ hbpos]; linarith only [he,h0]
  have hlogs := ((differentiableAt_const (1:ℂ)).add ((hda.sub hdb).div hdb (norm_pos_iff.mp hbpos))).clog
    (Complex.mem_slitPlane_of_norm_lt_one hdiv)
  have f (n : ℕ) : DifferentiableAt ℂ (fun t => Complex.log (1+factorCorrection n (a t) (b t))) s := by
    have hd (n : ℕ) (g : ℂ → ℂ) (hg : DifferentiableAt ℂ g s) :
        DifferentiableAt ℂ (fun t => thetaDeviation n (g t)) s := by unfold thetaDeviation; fun_prop
    have hF := factorCorrection_bound ha.le hb n
    apply DifferentiableAt.clog
    · exact (differentiableAt_const (1:ℂ)).add (((hd n a hda).sub (hd n b hdb)).div
        ((differentiableAt_const (1:ℂ)).add (hd n b hdb)) (theta_factor_ne_zero hb n))
    · exact Complex.mem_slitPlane_of_norm_lt_one (by linarith only [hF,he])
  exact (hlogs.add (DifferentiableAt.fun_sum fun n _ => f n)).add ((thetaLogTail_diff ha).comp s hda)

theorem edgeLogError_derivative {L : ℂ} (hl : 0.27 ≤ ‖L‖) (hu : ‖L‖ ≤ 0.64)
    (hx : ‖L^2-((inradius^2:ℝ):ℂ)‖ ≤ 0.225) : ‖deriv edgeLogError (L^2)‖ ≤ 6/10^18 := by
  let s := L^2
  have hlo : 0.0729≤‖s‖ := by
    dsimp [s]; rw [norm_pow]; exact (by norm_num : (0.0729:ℝ)≤0.27^2).trans ((sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hl)
  have hhi : ‖s‖≤0.4096 := by
    dsimp [s]; rw [norm_pow]; exact ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hu).trans (by norm_num)
  have H (t : ℂ) (ht : t ∈ closedBall s 0.004) :
      0.036≤‖t‖ ∧ ‖t‖≤0.49 ∧ ‖t-((inradius^2:ℝ):ℂ)‖≤0.23 := by
    have hh : ‖t-s‖≤0.004 := by simpa only [mem_closedBall,dist_eq_norm] using ht
    have h := norm_sub_norm_le s t
    rw [norm_sub_rev] at h
    have hd := norm_add_le (t-s) (s-((inradius^2:ℝ):ℂ))
    rw [sub_add_sub_cancel] at hd
    exact ⟨by linarith,by linarith [norm_sub_norm_le t s],by linarith⟩
  have hd : DifferentiableOn ℂ edgeLogError (closedBall s 0.004) :=
    fun t ht => (edgeLogError_diff (H t ht).1 (H t ht).2.1 (H t ht).2.2).differentiableWithinAt
  apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f:=edgeLogError) (c:=s)
    (by norm_num : (0:ℝ)<0.004) (hd.diffContOnCl_ball Subset.rfl) (C:=23/10^21) ?_).trans (by norm_num)
  intro t ht
  obtain ⟨h1,h2,h3⟩ := H t (sphere_subset_closedBall ht)
  exact edgeLogError_bound h1 h2 h3

end SphericalLogEnergy.Sector
