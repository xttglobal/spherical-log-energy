/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.ArrayProgram

/-! Endpoint trigonometric bounds on the fixed monotonicity range used by
c07. Outside that range the existing verified evaluator is retained. -/

namespace Smale7

open LeanCert.Core LeanCert.Engine

theorem hull_mem_of_between (I J : IntervalRat) (a b x : ℝ)
    (ha : a ∈ I) (hb : b ∈ J) (hax : a ≤ x) (hxb : x ≤ b) :
    x ∈ IntervalRat.hull I J := by
  constructor
  · exact le_trans (by exact_mod_cast min_le_left I.lo J.lo) (le_trans ha.1 hax)
  · exact le_trans (le_trans hxb hb.2) (by exact_mod_cast le_max_right I.hi J.hi)

def sinEndpoints (I : IntervalRat) (depth : Nat) : IntervalRat :=
  if -(3 / 2 : ℚ) ≤ I.lo ∧ I.hi ≤ (3 / 2 : ℚ) then
    IntervalRat.hull (IntervalRat.sinComputable (IntervalRat.singleton I.lo) depth)
      (IntervalRat.sinComputable (IntervalRat.singleton I.hi) depth)
  else IntervalRat.sinComputable I depth

theorem sinEndpoints_mem (I : IntervalRat) (depth : Nat) (x : ℝ) (hx : x ∈ I) :
    Real.sin x ∈ sinEndpoints I depth := by
  unfold sinEndpoints
  split
  · rename_i h
    have hlo : -(Real.pi / 2) ≤ (I.lo : ℝ) := by
      have h' : ((-(3 / 2 : ℚ)) : ℝ) ≤ (I.lo : ℝ) := by
        simpa only [Rat.cast_neg] using (show ((-(3 / 2) : ℚ) : ℝ) ≤ (I.lo : ℝ) from Rat.cast_le.mpr h.1)
      norm_num at h'
      linarith [Real.pi_gt_three]
    have hhi : (I.hi : ℝ) ≤ Real.pi / 2 := by
      have h' : (I.hi : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr h.2
      norm_num at h'
      linarith [Real.pi_gt_three]
    exact hull_mem_of_between _ _ (Real.sin I.lo) (Real.sin I.hi) (Real.sin x)
      (IntervalRat.mem_sinComputable (IntervalRat.mem_singleton I.lo) depth)
      (IntervalRat.mem_sinComputable (IntervalRat.mem_singleton I.hi) depth)
      (Real.sin_le_sin_of_le_of_le_pi_div_two hlo (le_trans hx.2 hhi) hx.1)
      (Real.sin_le_sin_of_le_of_le_pi_div_two (le_trans hlo hx.1) hhi hx.2)
  · exact IntervalRat.mem_sinComputable hx depth

theorem absInterval_mem (I : IntervalRat) (x : ℝ) (hx : x ∈ I) :
    |x| ∈ IntervalRat.absInterval I := by
  unfold IntervalRat.absInterval
  split
  · rename_i h
    have hx0 : 0 ≤ x := le_trans (by exact_mod_cast h) hx.1
    simpa [abs_of_nonneg hx0] using hx
  · split
    · rename_i hlo hhi
      have hx0 : x ≤ 0 := le_trans hx.2 (by exact_mod_cast hhi)
      simpa [abs_of_nonpos hx0] using IntervalRat.mem_neg hx
    · rename_i hlo hhi
      constructor
      · simpa using abs_nonneg x
      · simp only [Rat.cast_max, Rat.cast_neg]
        rw [abs_le]
        constructor
        · have h := le_max_left (-(I.lo : ℝ)) (I.hi : ℝ)
          linarith [hx.1]
        · exact le_trans hx.2 (le_max_right _ _)

def cosEndpoints (I : IntervalRat) (depth : Nat) : IntervalRat :=
  if -(3 / 2 : ℚ) ≤ I.lo ∧ I.hi ≤ (3 / 2 : ℚ) then
    let J := IntervalRat.absInterval I
    IntervalRat.hull (IntervalRat.cosComputable (IntervalRat.singleton J.hi) depth)
      (IntervalRat.cosComputable (IntervalRat.singleton J.lo) depth)
  else IntervalRat.cosComputable I depth

theorem cosEndpoints_mem (I : IntervalRat) (depth : Nat) (x : ℝ) (hx : x ∈ I) :
    Real.cos x ∈ cosEndpoints I depth := by
  unfold cosEndpoints
  split
  · rename_i h
    let J := IntervalRat.absInterval I
    have hJ : (0 : ℚ) ≤ J.lo ∧ J.hi ≤ (3 / 2 : ℚ) := by
      dsimp [J, IntervalRat.absInterval]
      split
      · exact ⟨by assumption, h.2⟩
      · split
        · dsimp [IntervalRat.neg]
          constructor <;> linarith
        · simp only [max_le_iff]
          constructor
          · norm_num
          · constructor <;> linarith [h.1, h.2]
    have hJlo : (0 : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast hJ.1
    have hJhi : (J.hi : ℝ) ≤ Real.pi := by
      have hh : (J.hi : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hJ.2
      norm_num at hh
      linarith [Real.pi_gt_three]
    have habs : |x| ∈ J := absInterval_mem I x hx
    have hc := hull_mem_of_between _ _ (Real.cos J.hi) (Real.cos J.lo) (Real.cos |x|)
      (IntervalRat.mem_cosComputable (IntervalRat.mem_singleton J.hi) depth)
      (IntervalRat.mem_cosComputable (IntervalRat.mem_singleton J.lo) depth)
      (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hJhi habs.2)
      (Real.cos_le_cos_of_nonneg_of_le_pi hJlo (le_trans habs.2 hJhi) habs.1)
    simpa [J, Real.cos_abs] using hc
  · exact IntervalRat.mem_cosComputable hx depth

def sinEndpointsDyadic (I : IntervalDyadic) (cfg : DyadicConfig) : IntervalDyadic :=
  IntervalDyadic.ofIntervalRat (sinEndpoints I.toIntervalRat cfg.taylorDepth) cfg.precision

def cosEndpointsDyadic (I : IntervalDyadic) (cfg : DyadicConfig) : IntervalDyadic :=
  IntervalDyadic.ofIntervalRat (cosEndpoints I.toIntervalRat cfg.taylorDepth) cfg.precision

theorem sinEndpointsDyadic_mem (I : IntervalDyadic) (cfg : DyadicConfig)
    (hprec : cfg.precision ≤ 0) (x : ℝ) (hx : x ∈ I) :
    Real.sin x ∈ sinEndpointsDyadic I cfg :=
  IntervalDyadic.mem_ofIntervalRat (sinEndpoints_mem _ _ x hx) cfg.precision hprec

theorem cosEndpointsDyadic_mem (I : IntervalDyadic) (cfg : DyadicConfig)
    (hprec : cfg.precision ≤ 0) (x : ℝ) (hx : x ∈ I) :
    Real.cos x ∈ cosEndpointsDyadic I cfg :=
  IntervalDyadic.mem_ofIntervalRat (cosEndpoints_mem _ _ x hx) cfg.precision hprec

#print axioms sinEndpointsDyadic_mem
#print axioms cosEndpointsDyadic_mem

end Smale7
