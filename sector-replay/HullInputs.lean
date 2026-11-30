/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.ArchivedLeafCertificate

namespace SectorJet
open Smale7 Smale7.C07

theorem same_centre_inputs {l r : NumericLeaf} (hc : l.centre = r.centre) :
    leafInput l true = leafInput r true := by simp [leafInput,hc]

theorem same_box_inputs {l r : NumericLeaf} (hl : l.lo = r.lo) (hh : l.hi = r.hi) :
    leafInput l false = leafInput r false := by simp [leafInput,hl,hh]

def containsLeaf (outer inner : NumericLeaf) := decide (∀ i : Fin 3,
  outer.lo i ≤ inner.lo i ∧ inner.hi i ≤ outer.hi i)

theorem containsLeaf_sound {outer inner : NumericLeaf} {x : Parameters3}
    (hc : containsLeaf outer inner = true) (hx : LeafContains inner x) : LeafContains outer x := by
  intro i
  obtain ⟨a,b⟩ := (of_decide_eq_true hc) i
  exact ⟨(Rat.cast_le.mpr a).trans (hx i).1,(hx i).2.trans (Rat.cast_le.mpr b)⟩

end SectorJet
