/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic

namespace SphericalLogEnergy.Sector
open Finset

/-- Witnesses for the positive-first-convention Bernoulli numbers through weight 72. -/
def bernoulliTable : Array ℚ := #[
  1,
  (1/2),
  (1/6),
  0,
  (-1/30),
  0,
  (1/42),
  0,
  (-1/30),
  0,
  (5/66),
  0,
  (-691/2730),
  0,
  (7/6),
  0,
  (-3617/510),
  0,
  (43867/798),
  0,
  (-174611/330),
  0,
  (854513/138),
  0,
  (-236364091/2730),
  0,
  (8553103/6),
  0,
  (-23749461029/870),
  0,
  (8615841276005/14322),
  0,
  (-7709321041217/510),
  0,
  (2577687858367/6),
  0,
  (-26315271553053477373/1919190),
  0,
  (2929993913841559/6),
  0,
  (-261082718496449122051/13530),
  0,
  (1520097643918070802691/1806),
  0,
  (-27833269579301024235023/690),
  0,
  (596451111593912163277961/282),
  0,
  (-5609403368997817686249127547/46410),
  0,
  (495057205241079648212477525/66),
  0,
  (-801165718135489957347924991853/1590),
  0,
  (29149963634884862421418123812691/798),
  0,
  (-2479392929313226753685415739663229/870),
  0,
  (84483613348880041862046775994036021/354),
  0,
  (-1215233140483755572040304994079820246041491/56786730),
  0,
  (12300585434086858541953039857403386151/6),
  0,
  (-106783830147866529886385444979142647942017/510),
  0,
  (1472600022126335654051619428551932342241899101/64722),
  0,
  (-78773130858718728141909149208474606244347001/30),
  0,
  (1505381347333367003803076567377857208511438160235/4686),
  0,
  (-5827954961669944110438277244641067365282488301844260429/140100870)
]

private theorem table_recurrence : ∀ n : Fin 73,
    bernoulliTable[n.val]! = 1-∑ i ∈ range n.val,
      (Nat.fast_choose n.val i:ℚ)/(n.val-i+1:ℕ)*bernoulliTable[i]! := by
  decide +kernel

theorem bernoulliTable_correct (n : ℕ) (hn : n < 73) : bernoulli' n = bernoulliTable[n]! := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [bernoulli'_def,table_recurrence ⟨n,hn⟩]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [ih k (mem_range.mp hk) (by have := mem_range.mp hk; omega),Nat.choose_eq_fast_choose]
    push_cast
    rw [Nat.cast_sub (mem_range.mp hk).le]

theorem bernoulliTable_even {n : ℕ} (hn : n < 73) (he : Even n) :
    bernoulli n = bernoulliTable[n]! := by
  simpa [bernoulli,he.neg_one_pow] using bernoulliTable_correct n hn

end SphericalLogEnergy.Sector
