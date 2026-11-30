/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReplayCover
import Smale7.MeanValueCertificate

/-! Membership of the concrete archived input layout, including the packed
zero/one seeds for the first three derivative orders. Analytic constants
remain universally quantified within their stored enclosures. -/

namespace Smale7.C07

open LeanCert.Core LeanCert.Engine

set_option linter.unusedSimpArgs false

theorem arrayEnv_ofFn_append {n : Nat} (f : Fin n → IntervalDyadic)
    (tail : Array IntervalDyadic) (i : Nat) :
    arrayEnv (Array.ofFn f ++ tail) i =
      if h : i < n then f ⟨i, h⟩ else arrayEnv tail (i - n) := by
  by_cases hi : i < n
  · simp [arrayEnv, Array.getElem?_append, Array.getElem?_ofFn, hi]
  · simp [arrayEnv, Array.getElem?_append, Array.getElem?_ofFn, hi]

theorem mem_interval {x : ℝ} {lo hi : ℚ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) : x ∈ interval lo hi := by
  apply IntervalDyadic.mem_ofIntervalRat (prec := -100)
  constructor
  · exact le_trans (by exact_mod_cast min_le_left lo hi) hlo
  · exact le_trans hhi (by exact_mod_cast le_max_right lo hi)

def sectorEnv (constants : Nat → ℝ) (x : Parameters3) (i : Nat) : ℝ :=
  if h : i < 3 then x ⟨i, h⟩ else constants (i - 3)

theorem leafInput_mem (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3)
    (hx : ∀ i, (leaf.lo i : ℝ) ≤ x i ∧ x i ≤ (leaf.hi i : ℝ)) :
    envMemDyadic (sectorEnv constants x) (arrayEnv (leafInput leaf false)) := by
  intro i
  by_cases hi : i < 3
  · simp only [sectorEnv, leafInput, arrayEnv_ofFn_append, hi, ↓reduceDIte, ↓reduceIte]
    exact mem_interval (hx ⟨i, hi⟩).1 (hx ⟨i, hi⟩).2
  · simpa only [sectorEnv, leafInput, arrayEnv_ofFn_append, hi, ↓reduceDIte] using
      hconstants (i - 3)

theorem leafInput_centre_mem (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs)) :
    envMemDyadic (sectorEnv constants (fun i => (leaf.centre i : ℝ)))
      (arrayEnv (leafInput leaf true)) := by
  intro i
  by_cases hi : i < 3
  · simp only [sectorEnv, leafInput, arrayEnv_ofFn_append, hi, ↓reduceDIte, ↓reduceIte]
    exact mem_interval le_rfl le_rfl
  · simpa only [sectorEnv, leafInput, arrayEnv_ofFn_append, hi, ↓reduceDIte] using
      hconstants (i - 3)

private theorem inputPart0_size : inputPart0.size = 100 := by rfl

private theorem inputPart1_size : inputPart1.size = 100 := by rfl

private theorem inputPart2_size : inputPart2.size = 100 := by rfl

private theorem inputPart3_size : inputPart3.size = 100 := by rfl

private theorem inputPart4_size : inputPart4.size = 100 := by rfl

private theorem inputPart5_size : inputPart5.size = 100 := by rfl

private theorem inputPart6_size : inputPart6.size = 100 := by rfl

private theorem inputPart7_size : inputPart7.size = 100 := by rfl

private theorem inputPart8_size : inputPart8.size = 100 := by rfl

private theorem inputPart9_size : inputPart9.size = 100 := by rfl

private theorem inputPart10_size : inputPart10.size = 100 := by rfl

private theorem inputPart11_size : inputPart11.size = 100 := by rfl

private theorem inputPart12_size : inputPart12.size = 100 := by rfl

private theorem inputPart13_size : inputPart13.size = 100 := by rfl

private theorem inputPart14_size : inputPart14.size = 100 := by rfl

private theorem inputPart15_size : inputPart15.size = 100 := by rfl

private theorem inputPart16_size : inputPart16.size = 100 := by rfl

private theorem inputPart17_size : inputPart17.size = 100 := by rfl

private theorem inputPart18_size : inputPart18.size = 100 := by rfl

private theorem inputPart19_size : inputPart19.size = 100 := by rfl

private theorem inputPart20_size : inputPart20.size = 100 := by rfl

private theorem inputPart21_size : inputPart21.size = 100 := by rfl

private theorem inputPart22_size : inputPart22.size = 100 := by rfl

private theorem inputPart23_size : inputPart23.size = 100 := by rfl

private theorem inputPart24_size : inputPart24.size = 100 := by rfl

private theorem inputPart25_size : inputPart25.size = 38 := by rfl

theorem leafInput_size (leaf : NumericLeaf) (centre : Bool) :
    (leafInput leaf centre).size = sectorInputCount := by
  simp only [leafInput, Array.size_append, Array.size_ofFn, constantInputs,
    inputPart0_size, inputPart1_size, inputPart2_size, inputPart3_size, inputPart4_size, inputPart5_size, inputPart6_size, inputPart7_size, inputPart8_size, inputPart9_size, inputPart10_size, inputPart11_size, inputPart12_size, inputPart13_size, inputPart14_size, inputPart15_size, inputPart16_size, inputPart17_size, inputPart18_size, inputPart19_size, inputPart20_size, inputPart21_size, inputPart22_size, inputPart23_size, inputPart24_size, inputPart25_size]
  rfl

def coordinateDirection (j : Nat) (i : Nat) : ℝ := if i = j then 1 else 0

theorem coordinateDirection_eq_embed (j : Fin 3) :
    coordinateDirection j = embed3 (basis3 j) := by
  funext i
  by_cases hi : i < 3
  · simp [coordinateDirection, embed3, hi, basis3, Pi.single_apply,
      Fin.ext_iff, eq_comm]
  · have hij : i ≠ j.val := by omega
    simp [coordinateDirection, embed3, hi, hij]

theorem sectorEnv_parameter (constants : Nat → ℝ) (x d : Parameters3) :
    sectorEnv constants (x + d) = parameterEnv (sectorEnv constants x) d := by
  funext i
  by_cases hi : i < 3 <;> simp [sectorEnv, parameterEnv, embed3, hi]

theorem mem_default_zero : (0 : ℝ) ∈ (default : IntervalDyadic) := by
  change (0 : ℝ) ∈ IntervalDyadic.singleton LeanCert.Core.Dyadic.zero
  simpa [LeanCert.Core.Dyadic.zero, LeanCert.Core.Dyadic.toRat] using
    IntervalDyadic.mem_singleton LeanCert.Core.Dyadic.zero

theorem mem_integer_seed (b : Bool) :
    (if b then (1 : ℝ) else 0) ∈
      IntervalDyadic.singleton (LeanCert.Core.Dyadic.ofInt (if b then 1 else 0)) := by
  have h := IntervalDyadic.mem_singleton (LeanCert.Core.Dyadic.ofInt (if b then 1 else 0))
  cases b <;> norm_num [LeanCert.Core.Dyadic.toRat_ofInt] at h ⊢ <;> exact h

theorem derivativeInput_mem_zero (input : Array IntervalDyadic) (v : Nat → ℝ)
    (hmem : envMemDyadic v (arrayEnv input)) :
    envMemDyadic (jetInput [] v) (arrayEnv (derivativeInput input #[])) := by
  intro i
  by_cases hi : i < input.size
  · simpa [jetInput, derivativeInput, arrayEnv, Array.getElem?_ofFn, hi,
      Nat.mod_one] using hmem i
  · have hh : input[i]? = none := Array.getElem?_eq_none (by omega)
    simpa [jetInput, derivativeInput, arrayEnv, Array.getElem?_ofFn, hi, hh] using hmem i

theorem derivativeInput_mem_one (input : Array IntervalDyadic) (v : Nat → ℝ)
    (a : Nat) (ha : a < input.size)
    (hmem : envMemDyadic v (arrayEnv input)) :
    envMemDyadic (jetInput [coordinateDirection a] v)
      (arrayEnv (derivativeInput input #[a])) := by
  intro i
  generalize hqdef : i / 2 = q
  generalize hrdef : i % 2 = r
  have hr : r < 2 := by omega
  have hi : i = 2 * q + r := by omega
  subst i
  clear hqdef hrdef
  by_cases hq : q < input.size
  · interval_cases r
    · have hk : 2 * q < 2 * input.size := by omega
      simpa [jetInput, interleave, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq] using hmem q
    · have hk : 2 * q + 1 < 2 * input.size := by omega
      simpa [jetInput, interleave, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div] using
        mem_integer_seed (decide (q = a))
  · have hqa : q ≠ a := by omega
    interval_cases r
    · have hk : ¬ 2 * q < 2 * input.size := by omega
      have hh : input[q]? = none := Array.getElem?_eq_none (by omega)
      simpa [jetInput, interleave, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, hh] using hmem q
    · have hk : ¬ 2 * q + 1 < 2 * input.size := by omega
      simpa [jetInput, interleave, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, hqa, Nat.add_mod, Nat.add_div] using mem_default_zero

private theorem four_mul_mod_two (q : Nat) : (4 * q) % 2 = 0 := by omega
private theorem eight_mul_mod_two (q : Nat) : (8 * q) % 2 = 0 := by omega

private theorem four_mul_div_two (q : Nat) : (4 * q) / 2 = 2 * q := by omega
private theorem eight_mul_div_two (q : Nat) : (8 * q) / 2 = 4 * q := by omega

theorem derivativeInput_mem_two (input : Array IntervalDyadic) (v : Nat → ℝ)
    (a b : Nat) (ha : a < input.size) (hb : b < input.size)
    (hmem : envMemDyadic v (arrayEnv input)) :
    envMemDyadic (jetInput [coordinateDirection a, coordinateDirection b] v)
      (arrayEnv (derivativeInput input #[a,b])) := by
  intro i
  generalize hqdef : i / 4 = q
  generalize hrdef : i % 4 = r
  have hr : r < 4 := by omega
  have hi : i = 4 * q + r := by omega
  subst i
  clear hqdef hrdef
  by_cases hq : q < input.size
  · interval_cases r
    · have hk : 4 * q + 0 < 4 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using hmem q
    · have hk : 4 * q + 1 < 4 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using mem_integer_seed (decide (q = b))
    · have hk : 4 * q + 2 < 4 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using mem_integer_seed (decide (q = a))
    · have hk : 4 * q + 3 < 4 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using mem_integer_seed false
  · have hqa : q ≠ a := by omega
    have hqb : q ≠ b := by omega
    interval_cases r
    · have hk : ¬ 4 * q + 0 < 4 * input.size := by omega
      have hh : input[q]? = none := Array.getElem?_eq_none (by omega)
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hh] using hmem q
    · have hk : ¬ 4 * q + 1 < 4 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hqa, hqb] using mem_default_zero
    · have hk : ¬ 4 * q + 2 < 4 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hqa, hqb] using mem_default_zero
    · have hk : ¬ 4 * q + 3 < 4 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hqa, hqb] using mem_default_zero

theorem derivativeInput_mem_three (input : Array IntervalDyadic) (v : Nat → ℝ)
    (a b c : Nat) (ha : a < input.size) (hb : b < input.size) (hc : c < input.size)
    (hmem : envMemDyadic v (arrayEnv input)) :
    envMemDyadic (jetInput [coordinateDirection a, coordinateDirection b, coordinateDirection c] v)
      (arrayEnv (derivativeInput input #[a,b,c])) := by
  intro i
  generalize hqdef : i / 8 = q
  generalize hrdef : i % 8 = r
  have hr : r < 8 := by omega
  have hi : i = 8 * q + r := by omega
  subst i
  clear hqdef hrdef
  by_cases hq : q < input.size
  · interval_cases r
    · have hk : 8 * q + 0 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using hmem q
    · have hk : 8 * q + 1 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using mem_integer_seed (decide (q = c))
    · have hk : 8 * q + 2 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using mem_integer_seed (decide (q = b))
    · have hk : 8 * q + 3 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using mem_integer_seed false
    · have hk : 8 * q + 4 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using mem_integer_seed (decide (q = a))
    · have hk : 8 * q + 5 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using mem_integer_seed false
    · have hk : 8 * q + 6 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using mem_integer_seed false
    · have hk : 8 * q + 7 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ] using mem_integer_seed false
  · have hqa : q ≠ a := by omega
    have hqb : q ≠ b := by omega
    have hqc : q ≠ c := by omega
    interval_cases r
    · have hk : ¬ 8 * q + 0 < 8 * input.size := by omega
      have hh : input[q]? = none := Array.getElem?_eq_none (by omega)
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hh] using hmem q
    · have hk : ¬ 8 * q + 1 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hqa, hqb, hqc] using mem_default_zero
    · have hk : ¬ 8 * q + 2 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hqa, hqb, hqc] using mem_default_zero
    · have hk : ¬ 8 * q + 3 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hqa, hqb, hqc] using mem_default_zero
    · have hk : ¬ 8 * q + 4 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hqa, hqb, hqc] using mem_default_zero
    · have hk : ¬ 8 * q + 5 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hqa, hqb, hqc] using mem_default_zero
    · have hk : ¬ 8 * q + 6 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hqa, hqb, hqc] using mem_default_zero
    · have hk : ¬ 8 * q + 7 < 8 * input.size := by omega
      simpa [jetInput, interleave, liftDirection, coordinateDirection, derivativeInput, arrayEnv,
        Array.getElem?_ofFn, hk, hq, Nat.add_mod, Nat.add_div,
        four_mul_div_two, eight_mul_div_two, four_mul_mod_two, eight_mul_mod_two,
        List.range_succ, hqa, hqb, hqc] using mem_default_zero

theorem derivativeInput_size (input : Array IntervalDyadic) (ds : Array Nat) :
    (derivativeInput input ds).size = 2 ^ ds.size * input.size := by
  simp only [derivativeInput, Array.size_ofFn]

theorem derivativeInput_mem_upto_three (input : Array IntervalDyadic) (v : Nat → ℝ)
    (ds : List Nat) (hlen : ds.length ≤ 3)
    (hds : ∀ j ∈ ds, j < input.size)
    (hmem : envMemDyadic v (arrayEnv input)) :
    envMemDyadic (jetInput (ds.map coordinateDirection) v)
      (arrayEnv (derivativeInput input ds.toArray)) := by
  cases ds with
  | nil => exact derivativeInput_mem_zero input v hmem
  | cons a tail =>
      have ha := hds a (by simp)
      cases tail with
      | nil => exact derivativeInput_mem_one input v a ha hmem
      | cons b tail =>
          have hb := hds b (by simp)
          cases tail with
          | nil => exact derivativeInput_mem_two input v a b ha hb hmem
          | cons c tail =>
              have hc := hds c (by simp)
              cases tail with
              | nil => exact derivativeInput_mem_three input v a b c ha hb hc hmem
              | cons d tail => simp only [List.length_cons] at hlen; omega

theorem repeatedInputCount_mul (order next : Nat) :
    repeatedInputCount order next = 2 ^ order * next := by
  induction order generalizing next with
  | zero => simp [repeatedInputCount]
  | succ order ih => simp [repeatedInputCount, ih, pow_succ, Nat.mul_assoc]

theorem repeatedOutputIndex_mul (order index : Nat) :
    repeatedOutputIndex order index = 2 ^ order * index + (2 ^ order - 1) := by
  induction order generalizing index with
  | zero => simp [repeatedOutputIndex]
  | succ order ih =>
      have hpos : 0 < 2 ^ order := pow_pos (by decide) _
      simp only [repeatedOutputIndex, ih, pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      omega

/-- The value slot is preserved at every derivative order, even when it is
reused from a derivative evaluation instead of evaluated in a separate run. -/
theorem repeatedValue_correct (order : Nat) (ds : List (Nat → ℝ))
    (p : ExpressionProgram) (next index : Nat) (v : Nat → ℝ)
    (hlen : ds.length = order) (hwell : wellFormed p next = true) :
    runExpressions (repeatedDual order p) (repeatedInputCount order next)
        (jetInput ds v) (2 ^ order * index) = runExpressions p next v index := by
  induction order generalizing ds p next index v with
  | zero =>
      cases ds with
      | nil => simp [repeatedDual, repeatedInputCount, jetInput]
      | cons d ds => simp at hlen
  | succ order ih =>
      cases ds with
      | nil => simp at hlen
      | cons d ds =>
          have hlen' : (ds.map liftDirection).length = order := by simpa using hlen
          have h := ih (ds.map liftDirection) (dualProgram p) (2 * next) (2 * index)
            (interleave v d) hlen' (wellFormed_dualProgram _ _ hwell)
          simpa only [repeatedDual, repeatedInputCount, jetInput, pow_succ, Nat.mul_assoc,
            dualProgram_correct p next v d hwell, interleave_even, runDual_value] using h

/-- One successful packed evaluation proves the original domain, its value,
and the actual selected mixed derivative. No input-membership premise is
left on the transformed array. -/
theorem checked_packed_jet (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (p : ExpressionProgram) (input output : Array IntervalDyadic) (v : Nat → ℝ)
    (ds : List Nat) (index : Nat) (hlen : ds.length ≤ 3)
    (hds : ∀ j ∈ ds, j < input.size)
    (hmem : envMemDyadic v (arrayEnv input))
    (hwell : wellFormed p input.size = true)
    (hcheck : runExpressionArray cfg (repeatedDual ds.length p)
      (derivativeInput input ds.toArray) = some output) :
    programDomain p input.size v ∧
      runExpressions p input.size v index ∈ arrayEnv output (2 ^ ds.length * index) ∧
      higherDerivative (ds.map coordinateDirection) (fun w => runExpressions p input.size w index) v ∈
        arrayEnv output (2 ^ ds.length * index + (2 ^ ds.length - 1)) := by
  have hinput := derivativeInput_mem_upto_three input v ds hlen hds hmem
  have hsize : (derivativeInput input ds.toArray).size = repeatedInputCount ds.length input.size := by
    simp only [derivativeInput_size, List.size_toArray, repeatedInputCount_mul]
  have hr := runExpressionArray_correct cfg hprec (repeatedDual ds.length p)
    (jetInput (ds.map coordinateDirection) v) (derivativeInput input ds.toArray) output hinput hcheck
  rw [hsize] at hr
  have hd := higherDerivative_correct ds.length (ds.map coordinateDirection) p input.size v index
    (by simp) hwell hr.2
  refine ⟨hd.1, ?_, ?_⟩
  · have hv := hr.1 (2 ^ ds.length * index)
    rw [repeatedValue_correct ds.length (ds.map coordinateDirection) p input.size index v
      (by simp) hwell] at hv
    exact hv
  · rw [hd.2]
    simpa only [repeatedOutputIndex_mul] using hr.1 (repeatedOutputIndex ds.length index)

def LeafContains (leaf : NumericLeaf) (x : Parameters3) : Prop :=
  ∀ i, (leaf.lo i : ℝ) ≤ x i ∧ x i ≤ (leaf.hi i : ℝ)

def leafCentre (leaf : NumericLeaf) : Parameters3 := fun i => (leaf.centre i : ℝ)
def leafRadius (leaf : NumericLeaf) : Parameters3 := fun i => (leaf.radius i : ℝ)

theorem leaf_segment_contains (leaf : NumericLeaf) (x : Parameters3)
    (hc : LeafContains leaf (leafCentre leaf)) (hx : LeafContains leaf x)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    LeafContains leaf (leafCentre leaf + t • (x - leafCentre leaf)) := by
  intro i
  change (leaf.lo i : ℝ) ≤ leafCentre leaf i + t * (x i - leafCentre leaf i) ∧
    leafCentre leaf i + t * (x i - leafCentre leaf i) ≤ (leaf.hi i : ℝ)
  have hlo1 := mul_nonneg ht.1 (sub_nonneg.mpr (hx i).1)
  have hlo2 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hc i).1)
  have hhi1 := mul_nonneg ht.1 (sub_nonneg.mpr (hx i).2)
  have hhi2 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hc i).2)
  constructor <;> nlinarith

theorem leaf_displacement_inBox (leaf : NumericLeaf) (x : Parameters3)
    (hx : LeafContains leaf x)
    (hr : ∀ i, leaf.centre i - leaf.lo i ≤ leaf.radius i ∧
      leaf.hi i - leaf.centre i ≤ leaf.radius i) :
    InBox3 (leafRadius leaf) (x - leafCentre leaf) := by
  intro i
  rw [abs_le]
  have hlo : (leaf.centre i : ℝ) - (leaf.lo i : ℝ) ≤ (leaf.radius i : ℝ) :=
    by exact_mod_cast (hr i).1
  have hhi : (leaf.hi i : ℝ) - (leaf.centre i : ℝ) ≤ (leaf.radius i : ℝ) :=
    by exact_mod_cast (hr i).2
  change -(leaf.radius i : ℝ) ≤ x i - (leaf.centre i : ℝ) ∧
    x i - (leaf.centre i : ℝ) ≤ (leaf.radius i : ℝ)
  constructor <;> linarith [(hx i).1, (hx i).2]

/-- The original box, rather than its possibly larger symmetric radius box,
contains every segment used by the archived Taylor bounds. -/
theorem leaf_segment_input_mem (leaf : NumericLeaf) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hc : LeafContains leaf (leafCentre leaf)) (hx : LeafContains leaf x)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    envMemDyadic
      (parameterEnv (sectorEnv constants (leafCentre leaf)) (t • (x - leafCentre leaf)))
      (arrayEnv (leafInput leaf false)) := by
  rw [← sectorEnv_parameter]
  exact leafInput_mem leaf constants hconstants _ (leaf_segment_contains leaf x hc hx t ht)

/-- Instantiate packed evaluation at the complete finite sector formula,
covering both the archived box and the separate centre evaluation. -/
theorem checked_archived_jet (cfg : DyadicConfig) (hprec : cfg.precision ≤ 0)
    (leaf : NumericLeaf) (centre : Bool) (constants : Nat → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : if centre then x = leafCentre leaf else LeafContains leaf x)
    (ds : List Nat) (hlen : ds.length ≤ 3) (hds : ∀ j ∈ ds, j < 3)
    (output : Array IntervalDyadic)
    (hcheck : runExpressionArray cfg (repeatedDual ds.length sectorExpressionProgram)
      (derivativeInput (leafInput leaf centre) ds.toArray) = some output) :
    programDomain sectorExpressionProgram sectorInputCount (sectorEnv constants x) ∧
      runReal sectorProgram sectorInputCount (sectorEnv constants x) sectorOutput ∈
        arrayEnv output (2 ^ ds.length * sectorOutput) ∧
      higherDerivative (ds.map coordinateDirection)
        (fun w => runReal sectorProgram sectorInputCount w sectorOutput) (sectorEnv constants x) ∈
        arrayEnv output (2 ^ ds.length * sectorOutput + (2 ^ ds.length - 1)) := by
  have hmem : envMemDyadic (sectorEnv constants x) (arrayEnv (leafInput leaf centre)) := by
    cases centre
    · exact leafInput_mem leaf constants hconstants x hx
    · simp only [↓reduceIte] at hx
      subst x
      exact leafInput_centre_mem leaf constants hconstants
  have hindices : ∀ j ∈ ds, j < (leafInput leaf centre).size := by
    intro j hj
    rw [leafInput_size]
    have := hds j hj
    unfold sectorInputCount
    omega
  have hwell : wellFormed sectorExpressionProgram (leafInput leaf centre).size = true := by
    rw [leafInput_size]
    exact sectorWellFormed
  have h := checked_packed_jet cfg hprec sectorExpressionProgram (leafInput leaf centre)
    output (sectorEnv constants x) ds sectorOutput hlen hindices hmem hwell hcheck
  simpa only [leafInput_size, sectorExpressionProgram, runExpressions_of_instructions] using h

#print axioms leafInput_mem
#print axioms derivativeInput_mem_one
#print axioms derivativeInput_mem_two
#print axioms derivativeInput_mem_three
#print axioms leafInput_size
#print axioms checked_packed_jet
#print axioms leaf_segment_input_mem
#print axioms checked_archived_jet

end Smale7.C07
