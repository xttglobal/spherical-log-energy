/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatitudeBlockRotation

noncomputable section
namespace SphericalLogEnergy.Latitude
open Real Finset

def halfTurn (n : ℕ) : ℂ := Complex.exp ((π:ℂ)*Complex.I/n)
def fullTurn (n : ℕ) : ℂ := Complex.exp (2*(π:ℂ)*Complex.I/n)

theorem fullTurn_primitive {n : ℕ} (hn : 0<n) : IsPrimitiveRoot (fullTurn n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem halfTurn_pow {n : ℕ} (hn : 0<n) : halfTurn n ^ n = -1 := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [halfTurn,←Complex.exp_nat_mul,show (n:ℂ)*((π:ℂ)*Complex.I/n) = π*Complex.I by field_simp [nn]]
  exact Complex.exp_pi_mul_I

theorem norm_halfTurn {n : ℕ} (hn : 0<n) : ‖halfTurn n‖ = 1 := by
  have h := congrArg norm (halfTurn_pow hn)
  rw [norm_pow,norm_neg,norm_one] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (by simpa using h)

def staggeredCenter (n j : ℕ) (R : ℝ) : ℂ := halfTurn n ^ j * (R:ℂ)
def staggeredSite (n j a : ℕ) (R : ℝ) : ℂ := fullTurn n ^ a * staggeredCenter n j R

theorem center_norm {n : ℕ} (hn : 0<n) (j : ℕ) {R : ℝ} (hR : 0<R) : ‖staggeredCenter n j R‖=R := by
  simp [staggeredCenter,norm_halfTurn hn,hR.le,Real.norm_eq_abs,abs_of_pos hR]

private theorem site_pow {n : ℕ} (hn : 0<n) (j a : ℕ) (R : ℝ) :
    staggeredSite n j a R ^ n = (-1:ℂ)^j * (R^n:ℝ) := by
  rw [staggeredSite,staggeredCenter,mul_pow,mul_pow,pow_right_comm (fullTurn n) a n,
    (fullTurn_primitive hn).pow_eq_one,one_pow,one_mul,pow_right_comm (halfTurn n) j n,halfTurn_pow hn,Complex.ofReal_pow]

/-- The exact physical distance product from one outer vertex to a whole inner
row in a run of equal multiplicity. The sign of the correction alternates. -/
theorem staggered_cross_product {n : ℕ} (hn : 0<n) (p : Point) (j a d : ℕ)
    {r R : ℝ} (hr : 0<r) (hlt : r<R) :
    let w := staggeredSite n j a R
    let z := staggeredCenter n (j+d) r
    ∏ b ∈ range n, dist (chartPoint p w) (ringPoint p z (fullTurn n) b) =
      (2/(chartScale w * chartScale z)*R)^n * (1-(-1:ℝ)^d*(r/R)^n) := by
  dsimp only
  let w := staggeredSite n j a R
  let z := staggeredCenter n (j+d) r
  have hR := hr.trans hlt
  have q0 : 0 ≤ (r/R)^n := by positivity
  have q1 : (r/R)^n < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hR).mpr hlt) hn.ne'
  have ep : (-1:ℝ)^d ≤ 1 := (le_abs_self _).trans_eq (by simp)
  have factor : 0 < 1-(-1:ℝ)^d*(r/R)^n := by
    have := mul_le_mul_of_nonneg_right ep q0
    linarith
  have zp : z^n = (-1:ℂ)^(j+d) * (r^n:ℝ) := by
    simpa only [staggeredSite,pow_zero,one_mul] using site_pow hn (j+d) 0 r
  have diff : w^n-z^n = (-1:ℂ)^j * ((R:ℂ)^n) * ((1-(-1:ℝ)^d*(r/R)^n:ℝ):ℂ) := by
    rw [site_pow hn,zp,pow_add]
    push_cast
    rw [div_pow]
    have rr : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp [rr] <;> ring
  have mag : ‖w^n-z^n‖ = R^n * (1-(-1:ℝ)^d*(r/R)^n) := by
    rw [diff,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos factor]
    simp only [norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  change ∏ b ∈ range n, dist (chartPoint p w) (ringPoint p z (fullTurn n) b) = _
  rw [ring_chord_product hn (fullTurn_primitive hn),mag,mul_pow]
  ring

/-- Remove the occupied vertex before taking the log of a same-row distance
product. Every remaining term uses the physical chord distance. -/
theorem same_ring_energy {n : ℕ} (hn : 0<n) (p : Point) {z : ℂ} (nz : z≠0) (a : Fin n) :
    ∑ b ∈ range n, -log (dist (ringPoint p z (fullTurn n) a.val) (ringPoint p z (fullTurn n) b)) =
      -log (n:ℝ) - (n-1:ℕ)*log (2/(chartScale z*chartScale z)*‖z‖) := by
  let f (b : ℕ) := dist (ringPoint p z (fullTurn n) a.val) (ringPoint p z (fullTurn n) b)
  have h := ring_self_chord_product hn (fullTurn_primitive hn) p z a
  have az : 0 < 2/(chartScale z*chartScale z) := div_pos (by norm_num) (mul_pos (chartScale_pos _) (chartScale_pos _))
  have zz : 0 < ‖z‖ := norm_pos_iff.mpr nz
  have pp : 0 < ∏ b ∈ (range n).erase a.val, f b := h.symm ▸ mul_pos (pow_pos az _) (mul_pos (by positivity) (pow_pos zz _))
  have logs := congrArg log h
  rw [log_prod (prod_ne_zero_iff.mp pp.ne'),log_mul (pow_pos az _).ne' (mul_pos (Nat.cast_pos.mpr hn) (pow_pos zz _)).ne',
    log_mul (Nat.cast_pos.mpr hn).ne' (pow_pos zz _).ne',log_pow,log_pow] at logs
  rw [←sum_erase_add _ _ (mem_range.mpr a.isLt),dist_self,log_zero,neg_zero,add_zero,sum_neg_distrib,
    log_mul az.ne' zz.ne']
  linarith

end SphericalLogEnergy.Latitude
