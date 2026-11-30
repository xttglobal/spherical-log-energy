/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatticeSymmetry
import LatticeEisenstein
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

noncomputable section
namespace SphericalLogEnergy.Triangular
open Real EisensteinSeries ModularForm Sector

theorem periods_G (k : ℕ) : periods.G k = harmonicSum k := by
  rw [PeriodPair.G,← periods.latticeEquivProd.symm.toEquiv.tsum_eq]
  apply tsum_congr
  intro p
  change (((periods.latticeEquivProd.symm p).1)^k)⁻¹ = _
  rw [PeriodPair.latticeEquiv_symm_apply]
  dsimp [site,periods]
  ring_nf

theorem g₂_zero : periods.g₂ = 0 := by
  simp [PeriodPair.g₂,periods_G,harmonicSum_vanishes (k:=4) (by decide)]

private theorem scaled_G (k : ℕ) (hk : 3 ≤ k) :
    (spacing:ℂ)^k*periods.G k = 2*riemannZeta k*E hk periodRatio := by
  rw [periods_G,harmonicSum]
  have hs : (spacing:ℂ) ≠ 0 := by exact_mod_cast (show spacing ≠ 0 by unfold spacing; positivity)
  simp_rw [site,mul_pow,mul_inv_rev,mul_comm _ (((spacing:ℂ)^k)⁻¹)]
  rw [tsum_mul_left,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero k hs),one_mul,unscaled_eisenstein,
    tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
    show E hk periodRatio = (1/2:ℂ) • eisensteinSeriesSIF (N := 1) 0 k periodRatio from rfl,
    eisensteinSeriesSIF_apply,smul_eq_mul]
  ring

theorem E₄_periodRatio : E₄ periodRatio = 0 := by
  have h := scaled_G 4 (by decide)
  rw [periods_G,harmonicSum_vanishes (k:=4) (by decide),mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (by norm_num)
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num)))

private theorem zeta_six : riemannZeta 6 = (π:ℂ)^6/945 := by
  have h := riemannZeta_two_mul_nat (k:=3) (by decide)
  norm_num [show bernoulli 6 = 1/42 by decide +kernel,Nat.factorial] at h
  linear_combination h

theorem scaled_g₃ : (spacing:ℂ)^6*periods.g₃ = (8/27:ℂ)*π^6*E₆ periodRatio := by
  rw [PeriodPair.g₃,show (spacing:ℂ)^6*(140*periods.G 6) =
    140*((spacing:ℂ)^6*periods.G 6) by ring,scaled_G 6 (by decide)]
  change 140*(2*riemannZeta (6:ℂ)*E₆ periodRatio) = _
  rw [zeta_six]
  ring

/-- The modular discriminant specialized to the physical lattice of area one. -/
theorem eta_discriminant :
    (2*(π:ℂ))^12*eta tau^24 = -27*((spacing:ℂ)^6*periods.g₃)^2 := by
  have he := discriminant_eq_E₄_cube_sub_E₆_sq periodRatio
  change eta tau^24 = _ at he
  rw [he,E₄_periodRatio,scaled_g₃]
  ring

theorem weierstrass_equianharmonic {z : ℂ} (hz : z ∉ periods.lattice) :
    periods.derivWeierstrassP z^2 = 4*periods.weierstrassP z^3-periods.g₃ := by
  simpa [g₂_zero] using periods.derivWeierstrassP_sq z hz

theorem halfPeriod_critical : periods.derivWeierstrassP (periods.ω₁/2) = 0 := by
  let l : periods.lattice := ⟨periods.ω₁,periods.ω₁_mem_lattice⟩
  have h := periods.derivWeierstrassP_add_coe (-(periods.ω₁/2)) l
  rw [show -(periods.ω₁/2)+(l:ℂ) = periods.ω₁/2 by dsimp [l]; ring,
    periods.derivWeierstrassP_neg] at h
  exact CharZero.eq_neg_self_iff.mp h

theorem halfPeriod_cube : 4*periods.weierstrassP (periods.ω₁/2)^3 = periods.g₃ := by
  have h := weierstrass_equianharmonic periods.ω₁_div_two_notMem_lattice
  rw [halfPeriod_critical,zero_pow (by decide : 2 ≠ 0)] at h
  exact sub_eq_zero.mp h.symm

end SphericalLogEnergy.Triangular
