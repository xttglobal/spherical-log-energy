/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatticeSector
import Mathlib.Order.Interval.Finset.Box
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Triangular

private def unitSite (p : ℤ × ℤ) : ℂ := (p.1:ℂ)+(p.2:ℂ)*tau
private def shell (p : ℤ × ℤ) : ℕ := max p.1.natAbs p.2.natAbs
private def mass (n : ℕ) : ℝ := (512/27)/(n:ℝ)^5

private theorem unitSite_sq (p : ℤ × ℤ) :
    ‖unitSite p‖^2 = (p.1^2+p.1*p.2+p.2^2:ℤ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [unitSite,tau,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    show ((p.2:ℝ)*sqrt 3)^2=(p.2:ℝ)^2*3 by rw [mul_pow,Real.sq_sqrt (by norm_num)]]

private theorem shell_lower (p : ℤ × ℤ) : 3*(shell p:ℝ)^2 ≤ 4*‖unitSite p‖^2 := by
  rw [unitSite_sq]
  unfold shell
  rcases max_cases p.1.natAbs p.2.natAbs with ⟨h,_⟩ | ⟨h,_⟩ <;>
    rw [h] <;> push_cast <;> try simp only [Nat.cast_natAbs,Int.cast_abs,sq_abs]
  all_goals
    nlinarith [sq_nonneg ((p.1:ℝ)+2*p.2),sq_nonneg (2*(p.1:ℝ)+p.2)]

private theorem shell_term {p : ℤ × ℤ} {n k : ℕ} (hp : p ∈ box n)
    (hn : 0 < n) (hk : 6 ≤ k) :
    ‖((unitSite p)^k)⁻¹‖ ≤ (64/27)/(n:ℝ)^6 := by
  have he : shell p = n := Int.mem_box.mp hp
  have hl := shell_lower p
  rw [he] at hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < (p.1^2+p.1*p.2+p.2^2:ℤ) := by
    exact_mod_cast (show (0:ℝ) < ((p.1^2+p.1*p.2+p.2^2:ℤ):ℝ) by
      rw [← unitSite_sq]; nlinarith [sq_pos_of_pos hn'])
  have h₁ : 1 ≤ ‖unitSite p‖ := by
    have hq' : (1:ℝ) ≤ ((p.1^2+p.1*p.2+p.2^2:ℤ):ℝ) := by exact_mod_cast (show 1 ≤ _ by omega : 1 ≤ (p.1^2+p.1*p.2+p.2^2:ℤ))
    rw [← unitSite_sq] at hq'
    nlinarith [norm_nonneg (unitSite p)]
  have hpow := pow_le_pow_right₀ h₁ hk
  have hc := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 3*(n:ℝ)^2) hl 3
  rw [norm_inv,norm_pow,← one_div]
  apply (div_le_div_iff₀ (pow_pos (by linarith : 0 < ‖unitSite p‖) _) (pow_pos hn' _)).mpr
  nlinarith only [hpow,hc]

private theorem shell_mass (n k : ℕ) (hk : 6 ≤ k) :
    ∑ p ∈ box n, ‖((unitSite p)^k)⁻¹‖ ≤ mass n := by
  cases n with
  | zero => simp [box_zero,unitSite,mass,show k ≠ 0 by omega]
  | succ n =>
    apply (sum_le_sum (fun p hp => shell_term hp (Nat.succ_pos n) hk)).trans
    rw [sum_const,nsmul_eq_mul,Int.card_box (Nat.succ_ne_zero n)]
    dsimp [mass]
    push_cast
    have h : (n:ℝ)+1 ≠ 0 := by positivity
    apply le_of_eq
    field_simp
    <;> ring

private theorem mass_sum (m : ℕ) : ∑ i ∈ range (m+2), mass i ≤ 26 := by
  suffices h : ∑ i ∈ range (m+2), mass i ≤ (512/27)*(5/4-1/(4*((m:ℝ)+1))) by
    have ht : 0 ≤ 1/(4*((m:ℝ)+1)) := by positivity
    linarith
  induction m with
  | zero => norm_num [sum_range_succ,mass]
  | succ m ih =>
    rw [show m+1+2 = (m+2)+1 by omega,sum_range_succ]
    apply (add_le_add ih (le_refl _)).trans
    unfold mass
    push_cast
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity

private theorem sum_norm_bound (s : Finset (ℤ × ℤ)) {k : ℕ} (hk : 6 ≤ k) :
    ∑ p ∈ s, ‖((unitSite p)^k)⁻¹‖ ≤ 26 := by
  let m := s.sup shell
  have hmap (p : ℤ × ℤ) (hp : p ∈ s) : shell p ∈ range (m+2) :=
    mem_range.mpr (by have : shell p ≤ m := le_sup hp; omega)
  rw [← sum_fiberwise_of_maps_to hmap]
  apply (sum_le_sum (fun n _ => le_trans ?_ (shell_mass n k hk))).trans (mass_sum m)
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Int.mem_box.mpr (mem_filter.mp hp).2
  · intros
    positivity

theorem latticeHarmonic_bound {k : ℕ} (hk : 6 ≤ k) :
    |latticeHarmonic k| ≤ 26/((k:ℝ)*spacing^k) := by
  have hs : Summable (fun p : ℤ × ℤ => ‖((unitSite p)^k)⁻¹‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) (fun s => sum_norm_bound s hk)
  have ht := Real.tsum_le_of_sum_le (fun p : ℤ × ℤ => norm_nonneg (((unitSite p)^k)⁻¹))
    (fun s => sum_norm_bound s hk)
  have hu := (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs).trans ht)
  have hscale : 0 < spacing := by unfold spacing; positivity
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have he : latticeHarmonic k =
      (∑' p : ℤ × ℤ, ((unitSite p)^k)⁻¹).re/(k*spacing^k) := by
    unfold latticeHarmonic
    change (∑' p : ℤ × ℤ, (((spacing:ℂ)*unitSite p)^k)⁻¹).re/(k:ℝ) = _
    simp_rw [mul_pow,mul_inv_rev,mul_comm _ (((spacing:ℂ)^k)⁻¹)]
    rw [tsum_mul_left,← Complex.ofReal_pow,← Complex.ofReal_inv,Complex.re_ofReal_mul]
    ring
  rw [he,abs_div,abs_of_pos (mul_pos hk' (pow_pos hscale _))]
  exact div_le_div_of_nonneg_right hu (by positivity)

/-- The shortest nonzero vector of the physical triangular lattice has length at least `spacing`. -/
theorem spacing_le_norm_of_lattice {z : ℂ} (hz : z ∈ Triangular.lattice) (hn : z ≠ 0) : spacing ≤ ‖z‖ := by
  obtain ⟨i,j,rfl⟩ := hz
  change (spacing:ℂ)*unitSite (i,j) ≠ 0 at hn
  have hu := right_ne_zero_of_mul hn
  have hpos : 0 < ((i^2+i*j+j^2 : ℤ):ℝ) := by
    simpa only [← unitSite_sq (i,j)] using sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hZ : (0:ℤ) < i^2+i*j+j^2 := by exact_mod_cast hpos
  have h1 : (1:ℝ) ≤ ((i^2+i*j+j^2 : ℤ):ℝ) := by exact_mod_cast (show 1 ≤ _ by omega : 1 ≤ i^2+i*j+j^2)
  have hs : 0 < spacing := by unfold spacing; positivity
  change spacing ≤ ‖(spacing:ℂ)*unitSite (i,j)‖
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  apply le_mul_of_one_le_right hs.le
  have he := unitSite_sq (i,j)
  dsimp only at he
  nlinarith [norm_nonneg (unitSite (i,j))]

end SphericalLogEnergy.Sector
