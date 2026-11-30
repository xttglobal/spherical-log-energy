/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectorNome
import RationalBall

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset Polynomial

def nomeBall : RationalBall := ⟨(nomeLo+nomeHi)/2,(nomeHi-nomeLo)/2⟩
theorem nome_mem : nomeBall.mem nome := by
  dsimp [RationalBall.mem,nomeBall]
  push_cast
  rw [abs_le]
  constructor <;> linarith only [nome_interval.1,nome_interval.2]

private def thetaCoeffs : ℕ → ℕ → RationalBall
  | 0, 0 => .point 1
  | 0, _+1 => .point 0
  | n+1, k =>
    let t := nomeBall.pow (n+1)
    let a := ((RationalBall.point 1).add t.neg).pow 2
    let b := (RationalBall.point 4).mul t
    let u := (thetaCoeffs n k).mul a
    match k with
    | 0 => u
    | j+1 => u.add ((thetaCoeffs n j).mul b)

private def thetaProduct (n : ℕ) : ℝ[X] :=
  ∏ j ∈ range n, (C ((1-nome^(j+1))^2)+C (4*nome^(j+1))*X)

private theorem theta_coeff_mem (n k : ℕ) : (thetaCoeffs n k).mem ((thetaProduct n).coeff k) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [thetaCoeffs,thetaProduct,RationalBall.mem,RationalBall.point,Polynomial.coeff_one]
  | succ n ih =>
    have ht := RationalBall.pow_mem nome_mem (n+1)
    have ha := RationalBall.pow_mem (RationalBall.add_mem (RationalBall.point_mem 1) (RationalBall.neg_mem ht)) 2
    have hb := RationalBall.mul_mem (RationalBall.point_mem 4) ht
    rw [show thetaProduct (n+1) = thetaProduct n*(C ((1-nome^(n+1))^2)+C (4*nome^(n+1))*X)
      by simp [thetaProduct,prod_range_succ]]
    rw [mul_add,← mul_assoc,coeff_add,coeff_mul_C]
    cases k with
    | zero => simpa [thetaCoeffs,sub_eq_add_neg] using RationalBall.mul_mem (ih 0) ha
    | succ j =>
      rw [coeff_mul_X,coeff_mul_C]
      simpa [thetaCoeffs,sub_eq_add_neg] using
        RationalBall.add_mem (RationalBall.mul_mem (ih (j+1)) ha) (RationalBall.mul_mem (ih j) hb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem theta_data : ∀ j : Fin 9,
    let a := thetaCoeffs 8 j.val
    let b := Archive.scBounds[j.val]!
    b.lo ≤ a.center-a.error ∧ a.center+a.error ≤ b.hi := by decide +kernel

/-- All nine archived coefficients enclose the coefficients of the true eight-factor product. -/
theorem edge_theta_enclosed (j : Fin 9) :
    Archive.scBounds[j.val]!.contains (thetaPolynomial.coeff j.val) := by
  have h := abs_le.mp (theta_coeff_mem 8 j.val)
  obtain ⟨hl,hh⟩ := theta_data j
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hl' hh'
  change (Archive.scBounds[j.val]!.lo:ℝ) ≤ (thetaProduct 8).coeff j.val ∧
    (thetaProduct 8).coeff j.val ≤ (Archive.scBounds[j.val]!.hi:ℝ)
  constructor <;> linarith only [h.1,h.2,hl',hh']

end SphericalLogEnergy.Sector
