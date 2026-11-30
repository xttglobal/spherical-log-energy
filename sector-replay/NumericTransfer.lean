/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FastLookup
import NumericWindow

namespace Smale7.Fast

theorem numericWindow_ok {g : ℕ → Bool} {a n : ℕ} (hc : Numeric.window g a n = true) :
    Covers g a (a+n) := by
  have he (k a : ℕ) : window g a k = Numeric.window g a k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => simp only [window,Numeric.window,ih]
  exact window_ok ((he n a).trans hc)

end Smale7.Fast
