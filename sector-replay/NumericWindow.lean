/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeafTraceSound
import WeightedNode

namespace Smale7.Fast.Numeric

/-- Numeric modules import only the canonical circuit and fixed-point
arithmetic. The physical interpretation is imported at assembly time. -/
def window (g : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => g a && window g (a+1) n

end Smale7.Fast.Numeric
