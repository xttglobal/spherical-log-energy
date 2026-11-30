/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ThetaEdgeTrace
import HarmonicSeriesTail
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Set Metric Filter
open scoped Topology

private theorem cosineSum_diff : Differentiable ℂ cosineSum := by
  intro z
  let M := ‖z‖+1
  have h := Complex.differentiableOn_tsum_of_summable_norm (Real.summable_pow_div_factorial M)
    (F := cosineTerm) (U := ball 0 M) (fun i => by unfold cosineTerm; fun_prop) isOpen_ball (by
      intro i w hw
      have hm : ‖w‖ ≤ M := (show ‖w‖<M by simpa [mem_ball] using hw).le
      rw [cosineTerm,norm_div,norm_pow,Complex.norm_natCast]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hm i) (by positivity)
        (by exact_mod_cast Nat.factorial_le (show i≤2*i by omega)))
  exact h.differentiableAt (isOpen_ball.mem_nhds (by simp [M,mem_ball]))

private theorem sineProduct_diff : Differentiable ℂ thetaSineProduct := by
  let b (n : ℕ) : ℂ := (nome:ℂ)^(n+1)
  have hb (n : ℕ) : ‖b n‖ = ‖nome‖^(n+1) := by simp [b]
  have hs : Summable (fun n : ℕ => ‖nome‖^(n+1)) := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (norm_nonneg _) norm_nome_lt_one)
  have he : thetaSineProduct = fun w : ℂ => ∏' n : ℕ, (1+b n*(-2+b n+4*w^2)) := by
    funext w
    apply tprod_congr
    intro n
    dsimp [b]
    ring
  rw [he]
  intro z
  let M := ‖z‖+1
  have h := (hs.mul_right (3+4*M^2)).hasProdLocallyUniformlyOn_nat_one_add
    (f := fun n (w : ℂ) => b n*(-2+b n+4*w^2)) (K := ball 0 M) isOpen_ball
    (.of_forall fun n w hw => by
      have hm : ‖w‖ ≤ M := (show ‖w‖<M by simpa [mem_ball] using hw).le
      have hh : ‖b n‖ ≤ 1 := hb n ▸ pow_le_one₀ (norm_nonneg _) norm_nome_lt_one.le
      rw [norm_mul,hb]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h₁ := norm_add_le (-2 : ℂ) (b n)
      have h₂ := norm_add_le (-2+b n) (4*w^2)
      norm_num [norm_mul,norm_pow] at h₁ h₂
      nlinarith [((sq_le_sq₀ (norm_nonneg _) (by dsimp [M]; positivity)).mpr hm)])
    (fun n => by fun_prop)
  exact (h.differentiableOn (.of_forall fun n w _ => by fun_prop) isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (by simp [M,mem_ball]))

theorem edgeProduct_smooth : ContDiff ℝ ⊤ edgeProduct := by
  have hc : ContDiff ℝ ⊤ cosineSum := (cosineSum_diff.contDiff (n := ⊤)).restrict_scalars ℝ
  have hp : ContDiff ℝ ⊤ thetaSineProduct := (sineProduct_diff.contDiff (n := ⊤)).restrict_scalars ℝ
  have he : ContDiff ℝ ⊤ edgeCosine := hc.comp (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  exact he.mul (hp.comp he)

private theorem edgePoint_off_lattice {r : ℝ} (hr : 0<r) (hR : r<spacing) : edgePoint r ∉ Triangular.lattice := by
  have hsp : 0<spacing := by unfold spacing; positivity
  have hd : 0<Sector.inradius := by unfold Sector.inradius; positivity
  have hin : Sector.inradius < spacing := by unfold Sector.inradius; linarith
  have hp : 0 < ‖edgePoint r‖ ∧ ‖edgePoint r‖ < spacing := by
    rw [edgePoint]
    by_cases h : Sector.inradius ≤ r
    · rw [if_pos h]
      have hn : ‖(⟨Sector.inradius,sqrt (r^2-Sector.inradius^2)⟩ : ℂ)‖ = r := by
        apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
        rw [Complex.sq_norm,Complex.normSq_apply]
        change Sector.inradius*Sector.inradius+sqrt (r^2-Sector.inradius^2)*sqrt (r^2-Sector.inradius^2) = r^2
        rw [Real.mul_self_sqrt (by nlinarith [((sq_le_sq₀ hd.le hr.le).mpr h)])]
        ring
      simp [hn,hr,hR]
    · rw [if_neg h,Complex.norm_real,Real.norm_eq_abs]
      have hpos : 0 < Sector.inradius-sqrt (Sector.inradius^2-r^2) := sub_pos.mpr ((Real.sqrt_lt' hd).mpr (by nlinarith [sq_pos_of_pos hr]))
      rw [abs_of_pos hpos]
      exact ⟨hpos,by linarith [Real.sqrt_nonneg (Sector.inradius^2-r^2)]⟩
  exact fun hl => (not_le.mpr hp.2) (spacing_le_norm_of_lattice hl (norm_pos_iff.mp hp.1))

/-- The physical continued edge value is smooth across the meeting point r=a/2. -/
theorem edgeTrace_smoothAt {r : ℝ} (hr : 0<r) (hR : r<spacing) : ContDiffAt ℝ ⊤ edgeTrace r := by
  have he := thetaRatio_product (edgePoint r)
  dsimp only at he
  rw [sin_edgePoint hr.le,mul_assoc] at he
  change thetaRatio (edgePoint r) = edgePrefactor*edgeProduct (r^2) at he
  have hne : edgePrefactor*edgeProduct (r^2) ≠ 0 := he ▸ (thetaRatio_zero_iff _).not.mpr (edgePoint_off_lattice hr hR)
  have h : ContDiffAt ℝ ⊤ (fun t : ℝ => -(log ‖edgePrefactor*edgeProduct (t^2)‖)+π*(t^2-Sector.inradius^2)-vertexValue) r := by
    apply ContDiffAt.sub _ contDiffAt_const
    apply ContDiffAt.add _ (by fun_prop)
    have q : ContDiffAt ℝ ⊤ (fun t : ℝ => edgePrefactor*edgeProduct (t^2)) r := contDiffAt_const.mul (edgeProduct_smooth.contDiffAt.comp r (contDiffAt_id.pow 2))
    exact ((q.norm ℝ hne).log (norm_ne_zero_iff.mpr hne)).neg
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hr).mono (fun t ht => edgeTrace_product ht.le))

end SphericalLogEnergy.Sector
