/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LatticeSector

noncomputable section
namespace SphericalLogEnergy.Sector
open Finset Polynomial

/-- Horner evaluation starting with the leading coefficient. Input index `j`
is the lowest coefficient used and the final argument is the degree. -/
def horner (c : ℕ → ℝ) (x : ℝ) : ℕ → ℕ → ℝ
  | j, 0 => c j
  | j, n+1 => horner c x (j+1) n*x+c j

theorem horner_sum (c : ℕ → ℝ) (x : ℝ) (j n : ℕ) :
    horner c x j n = ∑ i ∈ range (n+1), c (j+i)*x^i := by
  induction n generalizing j with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,sum_mul,sum_range_succ' (fun i => c (j+i)*x^i) (n+1)]
    simp only [Nat.add_zero,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show j+(i+1) = (j+1)+i by omega,pow_succ]
    ring

theorem horner_eval (p : ℝ[X]) (x : ℝ) {n : ℕ} (hn : p.natDegree ≤ n) :
    horner p.coeff x 0 n = p.eval x := by
  rw [horner_sum,eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  simp

theorem horner_derivative_eval (p : ℝ[X]) (x : ℝ) {n : ℕ} (hn : p.natDegree ≤ n+1) :
    horner (fun k => (k+1:ℕ)*p.coeff (k+1)) x 0 n = p.derivative.eval x := by
  rw [← horner_eval _ _ (n:=n) (by have := natDegree_derivative_le p; omega)]
  congr 1
  funext k
  rw [coeff_derivative]
  push_cast
  ring

private theorem sum_lower_triangle {n : ℕ} (f : Fin n → Fin n → ℝ)
    (h : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j with j ≤ i, (if i=j then 1 else 2)*f i j := by
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [h j i]
  calc
    _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0)+
        (∑ i : Fin n, ∑ j : Fin n, if j ≤ i then f i j else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases he : i<j
      · simp [he,not_le.mpr he]
      · simp [he,le_of_not_gt he]
    _ = _ := by
      rw [hswap,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib,sum_filter]
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy j i with hl | rfl | hg
      · simp [hl,hl.le,hl.ne',two_mul]
      · simp
      · simp [not_le.mpr hg,not_lt.mpr hg.le]

/-- The archived node evaluator visits 91 pairs, doubling exactly the
strictly off-diagonal terms of the true 13-mode Dirichlet form. -/
theorem Modes.dirichlet_lower_triangle (M : Modes) :
    M.dirichlet = ∑ i, ∑ j with j ≤ i, (if i=j then 1 else 2)*
      ((modeOrder i:ℝ)*modeOrder j*M.radial i*M.radial j+M.angular i*M.angular j) /
      ((modeOrder i:ℝ)+modeOrder j) := by
  let f (i j : Fin 13) :=
    (((modeOrder i:ℝ)*M.radial i)*((modeOrder j:ℝ)*M.radial j)+M.angular i*M.angular j) /
      ((modeOrder i:ℝ)+modeOrder j)
  have hs (i j) : f i j = f j i := by dsimp [f]; rw [add_comm (modeOrder j:ℝ)]; ring
  rw [show M.dirichlet = ∑ i, ∑ j, f i j by rfl,sum_lower_triangle f hs]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp [f]
  ring

end SphericalLogEnergy.Sector
