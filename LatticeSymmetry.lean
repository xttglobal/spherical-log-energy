/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatticeSector
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace SphericalLogEnergy.Triangular
open Real Complex
open scoped ComplexConjugate

def site (p : ℤ × ℤ) : ℂ := (spacing:ℂ)*((p.1:ℂ)+(p.2:ℂ)*tau)

def periods : PeriodPair where
  ω₁ := (spacing:ℂ)
  ω₂ := (spacing:ℂ)*tau
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro s t h
    have hs : 0 < spacing := by unfold spacing; positivity
    have hi := congrArg Complex.im h
    simp [tau,Complex.mul_im] at hi
    have ht : t = 0 := hi.resolve_right hs.ne'
    subst t
    simpa [Complex.real_smul,hs.ne'] using h

theorem periods_lattice : (periods.lattice : Set ℂ) = lattice := by
  ext z
  rw [SetLike.mem_coe,PeriodPair.mem_lattice]
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨i,j,by dsimp [periods]; ring⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨i,j,by dsimp [periods]; ring⟩

def rotateSite : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (-p.2,p.1+p.2)
  invFun p := (p.2+p.1,-p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def conjugateSite : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1+p.2,-p.2)
  invFun p := (p.1+p.2,-p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem tau_sq : tau^2 = tau-1 := by
  apply Complex.ext <;> simp [tau,pow_two,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]

theorem tau_primitive : IsPrimitiveRoot tau 6 := by
  rw [tau_eq,show (((π/3:ℝ):ℂ)*I) = 2*π*I/((6:ℕ):ℂ) by push_cast; ring]
  exact Complex.isPrimitiveRoot_exp 6 (by decide)

theorem site_rotate (p : ℤ × ℤ) : site (rotateSite p) = tau*site p := by
  dsimp [site,rotateSite]
  push_cast
  linear_combination -(spacing:ℂ)*(p.2:ℂ)*tau_sq

theorem site_conjugate (p : ℤ × ℤ) : site (conjugateSite p) = conj (site p) := by
  have h : conj tau = 1-tau := by apply Complex.ext <;> simp [tau] <;> ring
  dsimp [site,conjugateSite]
  push_cast
  simp [map_mul,map_add,h]
  ring_nf
  <;> simp

def harmonicSum (k : ℕ) : ℂ := ∑' p : ℤ × ℤ, ((site p)^k)⁻¹

theorem harmonicSum_real (k : ℕ) : conj (harmonicSum k) = harmonicSum k := by
  unfold harmonicSum
  rw [Complex.conj_tsum]
  simp only [map_inv₀,map_pow,← site_conjugate]
  exact conjugateSite.tsum_eq (fun p => ((site p)^k)⁻¹)

theorem harmonicSum_vanishes {k : ℕ} (hk : ¬ 6 ∣ k) : harmonicSum k = 0 := by
  have he := rotateSite.tsum_eq (fun p => ((site p)^k)⁻¹)
  simp only [site_rotate,mul_pow,mul_inv_rev,tsum_mul_right] at he
  change harmonicSum k*(tau^k)⁻¹ = harmonicSum k at he
  have h₀ : (tau^k)⁻¹ ≠ 1 := by
    intro h
    apply hk
    apply (tau_primitive.pow_eq_one_iff_dvd k).mp
    simpa only [inv_inv,inv_one] using congrArg Inv.inv h
  exact (mul_eq_zero.mp (show harmonicSum k*((tau^k)⁻¹-1) = 0 by
    rw [mul_sub,he,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr h₀)

end SphericalLogEnergy.Triangular
