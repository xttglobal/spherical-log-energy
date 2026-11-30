/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhasePolynomialData
import FiniteTranslation

namespace Smale7.Fast.Profile.PolynomialForm.Enclosure
open SphericalLogEnergy SphericalLogEnergy.Sector LeanCert.Core Polynomial Finset
open scoped Polynomial BigOperators
open PhysicalCells

theorem zero_mem : (0:ℝ) ∈ zeroBox := by simpa [zeroBox] using IntervalRat.mem_singleton 0

@[simp] theorem pack_at {d k : ℕ} (f : ℕ→IntervalRat) (h : k≤d) : (pack d f) k=f k := by
  have hk : k<d+1 := by omega
  change (Array.ofFn (fun j : Fin (d+1) => f j.val))[k]?.getD _ = _
  simp [hk]

@[simp] theorem pack_after {d k : ℕ} (f : ℕ→IntervalRat) (h : d<k) : (pack d f) k=zeroBox := by
  have hk : ¬k<d+1 := by omega
  change (Array.ofFn (fun j : Fin (d+1) => f j.val))[k]?.getD _ = _
  simp [hk]

structure Covers (d : ℕ) (p : ℝ[X]) (a : Seq) : Prop where
  degree : p.natDegree≤d
  mem : ∀ k, p.coeff k∈a k

theorem covers_pack {p : ℝ[X]} {d : ℕ} {f : ℕ→IntervalRat} (hd : p.natDegree≤d)
    (h : ∀ k≤d, p.coeff k∈f k) : Covers d p (pack d f) := by
  refine ⟨hd,fun k => ?_⟩
  by_cases hk : k≤d
  · simpa [hk] using h k hk
  · have lt := Nat.lt_of_not_ge hk
    rw [pack_after _ lt,coeff_eq_zero_of_natDegree_lt (hd.trans_lt lt)]
    exact zero_mem

theorem times_mem {x y : ℝ} {a b : IntervalRat} (hx : x∈a) (hy : y∈b) :
    x*y∈times a b := by
  rw [times]; split_ifs with h
  · rcases h with ha|hb
    · have ⟨hl,hu⟩ := hx
      have hz : x=0 := le_antisymm (by simpa [ha.2] using hu) (by simpa [ha.1] using hl)
      simpa [hz] using zero_mem
    · have ⟨hl,hu⟩ := hy
      have hz : y=0 := le_antisymm (by simpa [hb.2] using hu) (by simpa [hb.1] using hl)
      simpa [hz] using zero_mem
  · exact mem_bmul hx hy

theorem sum_mem (n : ℕ) (f : Fin n→ℝ) (a : Fin n→IntervalRat) (h : ∀ i, f i∈a i) :
    (∑ i, f i)∈sumBox n a := by
  induction n with
  | zero => simpa [sumBox] using zero_mem
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; exact mem_badd (ih _ _ (fun i => h i.castSucc)) (h _)

@[simp] theorem tabulate_at {n : ℕ} (v : Fin n→α) (k : Fin n) : tabulate v k=v k := by
  change (Vector.ofFn v)[k.val] = _
  simp

theorem mono_covers {x : ℝ} {v : IntervalRat} {d j : ℕ} (hx : x∈v) (hj : j≤d) :
    Covers d (C x*X^j) (mono d j v) := by
  apply covers_pack ((natDegree_C_mul_le ..).trans (by simpa using hj))
  intro k hk
  by_cases h : k=j
  · simpa [coeff_C_mul_X_pow,h] using hx
  · simpa [coeff_C_mul_X_pow,h,Ne.symm h] using zero_mem

theorem negate_covers {d : ℕ} {p : ℝ[X]} {a : Seq} (h : Covers d p a) :
    Covers d (-p) (negate d a) := by
  apply covers_pack (by simpa using h.degree)
  intro k _; simpa using mem_bneg (h.mem k)

theorem scale_covers {d : ℕ} {p : ℝ[X]} {a : Seq} {x : ℝ} {v : IntervalRat}
    (hx : x∈v) (h : Covers d p a) : Covers d (C x*p) (scale d v a) := by
  apply covers_pack ((natDegree_C_mul_le ..).trans h.degree)
  intro k _; simpa [coeff_C_mul] using times_mem hx (h.mem k)

theorem total_covers {n d : ℕ} {p : Fin n→ℝ[X]} {a : Fin n→Seq}
    (h : ∀ i, Covers d (p i) (a i)) : Covers d (∑ i,p i) (total n d a) := by
  unfold total
  refine covers_pack ?_ ?_
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ => coeff_eq_zero_of_natDegree_lt ((h i).degree.trans_lt hk)
  · intro k _
    simp only [finsetSum_coeff,tabulate_at]
    exact sum_mem n _ _ (fun i => (h i).mem k)

theorem cauchy_covers {d e : ℕ} {p q : ℝ[X]} {a b : Seq}
    (hp : Covers d p a) (hq : Covers e q b) : Covers (d+e) (p*q) (cauchy d e a b) := by
  apply covers_pack ((natDegree_mul_le ..).trans (Nat.add_le_add hp.degree hq.degree))
  intro k _
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← Fin.sum_univ_eq_sum_range]
  exact sum_mem (k+1) _ _ (fun j => times_mem (hp.mem j.val) (hq.mem (k-j.val)))

theorem horner_mem {p : ℕ→ℝ} {a : ℕ→IntervalRat} {x : ℝ} {z : IntervalRat}
    (h : ∀ k,p k∈a k) (hx : x∈z) (j n : ℕ) :
    horner p x j n ∈ hornerBox a z j n := by
  induction n generalizing j with
  | zero => exact h j
  | succ n ih => exact mem_badd (times_mem (ih (j+1)) hx) (h j)

theorem eval_mem {d : ℕ} {p : ℝ[X]} {a : Seq} (h : Covers d p a)
    {x : ℝ} {z : IntervalRat} (hx : x∈z) : p.eval x ∈ hornerBox a z 0 d := by
  rw [← horner_eval p x h.degree]
  exact horner_mem h.mem hx 0 d

end Smale7.Fast.Profile.PolynomialForm.Enclosure
