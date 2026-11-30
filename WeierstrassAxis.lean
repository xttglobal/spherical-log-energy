/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Equianharmonic
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace SphericalLogEnergy.Triangular
open Real Complex Set Filter Topology
open scoped ComplexConjugate

private theorem site_sum (f : ℂ → ℂ) :
    (∑' l : periods.lattice, f l) = ∑' p, f (site p) := by
  rw [← periods.latticeEquivProd.symm.toEquiv.tsum_eq]
  apply tsum_congr
  intro p
  congr 1
  change (periods.latticeEquivProd.symm p).1 = site p
  rw [PeriodPair.latticeEquiv_symm_apply]
  dsimp [periods,site]
  ring

def realP (x : ℝ) := (periods.weierstrassP x).re
def realP' (x : ℝ) := (periods.derivWeierstrassP x).re

theorem realP_coe (x : ℝ) : (realP x:ℂ) = periods.weierstrassP x := by
  apply Complex.conj_eq_iff_re.mp
  rw [PeriodPair.weierstrassP,site_sum (fun l => 1/((x:ℂ)-l)^2-1/l^2),Complex.conj_tsum]
  simp only [map_sub,map_div₀,map_one,map_pow,Complex.conj_ofReal,← site_conjugate]
  exact conjugateSite.tsum_eq (fun p => 1/((x:ℂ)-site p)^2-1/(site p)^2)

theorem realP'_coe (x : ℝ) : (realP' x:ℂ) = periods.derivWeierstrassP x := by
  apply Complex.conj_eq_iff_re.mp
  rw [PeriodPair.derivWeierstrassP,site_sum (fun l => 2/((x:ℂ)-l)^3),map_neg,Complex.conj_tsum]
  simp only [map_sub,map_div₀,map_ofNat,map_pow,Complex.conj_ofReal,← site_conjugate]
  exact congrArg Neg.neg (conjugateSite.tsum_eq (fun p => 2/((x:ℂ)-site p)^3))

theorem real_not_lattice {x : ℝ} (hx : 0 < x) (hxa : x < spacing) : (x:ℂ) ∉ periods.lattice := by
  intro hm
  obtain ⟨k,m,h⟩ := (show (x:ℂ) ∈ lattice by rw [← periods_lattice]; exact hm)
  have hs : 0 < spacing := by unfold spacing; positivity
  have him := congrArg Complex.im h
  have hm0 : m = 0 := by
    by_contra hne
    have ht : (m:ℝ) ≠ 0 := by exact_mod_cast hne
    simpa [tau,Complex.mul_im,hs.ne',ht,Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (3:ℝ))]
      using him
  subst m
  have hreal : x = spacing*(k:ℝ) := by simpa [Complex.mul_re] using congrArg Complex.re h
  rw [hreal] at hx hxa
  have hp := (mul_pos_iff_of_pos_left hs).mp hx
  have hlt : (k:ℝ) < 1 := (mul_lt_mul_iff_right₀ hs).mp (by simpa only [mul_one] using hxa)
  have hkp : 0 < k := by exact_mod_cast hp
  have hkl : k < 1 := by exact_mod_cast hlt
  omega

private theorem hasDerivAt_P (z : ℂ) (hz : z ∉ periods.lattice) :
    HasDerivAt periods.weierstrassP (periods.derivWeierstrassP z) z := by
  rw [← periods.deriv_weierstrassP]
  exact (periods.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt

theorem second_derivative_P (z : ℂ) (hz : z ∉ periods.lattice) :
    deriv periods.derivWeierstrassP z = 6*periods.weierstrassP z^2 := by
  let U : Set ℂ := (periods.lattice : Set ℂ)ᶜ
  have hU : IsOpen U := periods.isClosed_lattice.isOpen_compl
  have ha := periods.analyticOnNhd_derivWeierstrassP
  have hc : IsPreconnected U := (Set.Countable.isConnected_compl_of_one_lt_rank
    (by simp : 1 < Module.rank ℝ ℂ) (countable_of_Lindelof_of_discrete (X:=periods.lattice))).2
  have hh := meromorphicOrderAt_deriv_eq_sub_one (by norm_num : ((-2:ℤ):ℂ) ≠ 0)
    (show meromorphicOrderAt periods.weierstrassP 0 = ↑(-2:ℤ) by
      simpa using periods.order_weierstrassP 0 (zero_mem _))
  rw [periods.deriv_weierstrassP] at hh
  have hev := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (periods.meromorphic_derivWeierstrassP 0)).mp
    (show meromorphicOrderAt periods.derivWeierstrassP 0 ≠ ⊤ by rw [hh]; simp)
  obtain ⟨z₀,h₀⟩ := hev.exists
  have hz₀ : z₀ ∈ U := fun h => h₀ (periods.derivWeierstrassP_coe ⟨_,h⟩)
  have hb : AnalyticOnNhd ℂ (fun w => 6*periods.weierstrassP w^2) U :=
    fun w hw => analyticAt_const.mul ((periods.analyticOnNhd_weierstrassP w hw).pow _)
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun w hw => (ha w hw).deriv) hb hc hz₀ ?_ hz
  filter_upwards [hU.mem_nhds hz₀,(ha z₀ hz₀).continuousAt.eventually_ne h₀] with w hw hn
  have he : (fun v => periods.derivWeierstrassP v^2) =ᶠ[𝓝 w]
      fun v => 4*periods.weierstrassP v^3-periods.g₃ :=
    Filter.eventually_of_mem (hU.mem_nhds hw) fun v hv => weierstrass_equianharmonic hv
  have dl := ((ha w hw).differentiableAt.hasDerivAt.pow 2)
  have dr := (((hasDerivAt_P w hw).pow 3).const_mul 4).sub_const periods.g₃
  have e := dl.unique (dr.congr_of_eventuallyEq he)
  apply mul_left_cancel₀ (a := 2*periods.derivWeierstrassP w) (mul_ne_zero (by norm_num) hn)
  convert e using 1 <;> norm_num <;> ring

theorem hasDerivAt_realP {x : ℝ} (hx : 0 < x) (hxa : x < spacing) :
    HasDerivAt realP (realP' x) x := (hasDerivAt_P x (real_not_lattice hx hxa)).real_of_complex

theorem hasDerivAt_realP' {x : ℝ} (hx : 0 < x) (hxa : x < spacing) :
    HasDerivAt realP' (6*realP x^2) x := by
  have hz := real_not_lattice hx hxa
  change HasDerivAt (fun t : ℝ => (periods.derivWeierstrassP (t:ℂ)).re) _ x
  apply (periods.analyticOnNhd_derivWeierstrassP x hz).differentiableAt.hasDerivAt.real_of_complex.congr_deriv
  rw [second_derivative_P x hz,← realP_coe]
  simp only [← Complex.ofReal_pow,← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.ofReal_re]

end SphericalLogEnergy.Triangular
