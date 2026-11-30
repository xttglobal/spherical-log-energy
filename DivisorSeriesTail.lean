/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatticeEisenstein
import SectorNome

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def envelope (n : ℕ) : ℝ := (n:ℝ)^72*(1/200)^n

private theorem envelope_step (n : ℕ) (hn : 128 ≤ n) :
    envelope (n+1) ≤ envelope n*(1/2) := by
  have h : (n:ℝ)+1 ≤ (129/128)*(n:ℝ) := by
    have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (n:ℝ)+1) h 72
  unfold envelope
  rw [Nat.cast_add_one,pow_succ (1/200:ℝ)]
  apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
  rw [mul_pow]
  calc
    _ = ((n:ℝ)^72*(1/200)^n)*((129/128)^72/200) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

private theorem envelope_bound (n : ℕ) :
    envelope (n+128) ≤ envelope 128*(1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+128 = (n+128)+1 by omega,pow_succ]
    exact (envelope_step (n+128) (by omega)).trans (by rw [← mul_assoc]; gcongr)

private theorem sigma_bound {k n : ℕ} (hk : k ≤ 72) (hn : 1 ≤ n) :
    |(σ (k-1) n:ℝ)*nome^n| ≤ envelope n := by
  have he : k-1+1 ≤ 72 := by omega
  have hs := (ArithmeticFunction.sigma_le_pow_succ (k-1) n).trans (Nat.pow_le_pow_right hn he)
  have hq : |nome| ≤ 1/200 := by
    have ⟨hl,hh⟩ := nome_interval
    rw [abs_le]
    norm_num [nomeLo,nomeHi] at hl hh
    constructor <;> linarith
  rw [abs_mul,abs_pow,abs_of_nonneg (show (0:ℝ) ≤ (σ (k-1) n:ℝ) by positivity)]
  exact mul_le_mul (by exact_mod_cast hs) (pow_le_pow_left₀ (abs_nonneg _) hq _) (by positivity) (by positivity)

/-- Uniform Fourier tail after all positive indices below 128, including weight 72. -/
theorem divisorSeries_tail {k : ℕ} (hk : k ≤ 72) :
    |divisorSeries k nome-∑ n ∈ range 127, (σ (k-1) (n+1):ℝ)*nome^(n+1)| ≤ 1/10^140 := by
  let f (n : ℕ) : ℝ := (σ (k-1) (n+1):ℝ)*nome^(n+1)
  have hgeo := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)).mul_left (envelope 128)
  have hterm (n : ℕ) : ‖f (n+127)‖ ≤ envelope 128*(1/2)^n := by
    rw [Real.norm_eq_abs]
    exact (sigma_bound (n := n+128) hk (by omega)).trans (envelope_bound n)
  have hs := Summable.of_norm_bounded hgeo.summable hterm
  have ht := (summable_nat_add_iff (f := f) 127).mp hs
  have hsum : HasSum (fun n => f (n+127)) ((∑' n, f n)-∑ n ∈ range 127, f n) :=
    (hasSum_nat_add_iff' (f := f) 127).mpr ht.hasSum
  have h := hsum.norm_le_of_bounded hgeo hterm
  rw [Real.norm_eq_abs] at h
  unfold divisorSeries
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (σ (k-1) n:ℝ)*nome^n)]
  exact h.trans (by norm_num [envelope])

end SphericalLogEnergy.Sector
