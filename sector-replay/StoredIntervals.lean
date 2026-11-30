/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
namespace SectorJet

/-- Data-only modules import this type without loading the analytic proof library. -/
inductive StoredInterval where
  | fixed (lo hi : Int)
  | general (lo e hi f : Int)
  deriving Inhabited

end SectorJet
