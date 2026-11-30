/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ProfileJetCache
import ProfileJetPhaseLookup

namespace Smale7.Fast.Profile.ProfileJets.PhaseLookup
open LeanCert.Core PolynomialForm Polynomial
open scoped Polynomial

abbrev Packed := Fin 9 → Array (ℤ × ℤ)

def unpack (a : Packed) (f : Fin 9) (k : ℕ) : IntervalRat :=
  if k ≤ degree f then
    let (lo,hi) := (a f)[k]?.getD (0,0)
    fixedBox lo hi
  else IntervalRat.singleton 0

def checks (node : Fin 96) (a : Packed) (f : Fin 9) : Bool :=
  decide (∀ k : Fin (degree f + 1), encl (unpack a f k) (read node f k) = true)

theorem unpack_mem (node : Fin 96) (a : Packed) (h : ∀ f, checks node a f = true)
    (f : Fin 9) (k : ℕ) : physicalPhase node f k ∈ unpack a f k := by
  by_cases hk : k ≤ degree f
  · have h' : ∀ j : Fin (degree f + 1), encl (unpack a f j) (read node f j) = true :=
      of_decide_eq_true (h f)
    apply encl_mem (h' ⟨k,Nat.lt_succ_of_le hk⟩)
    rw [read_eq_range]
    exact coeff_mem node f k
  · have dz := coeff_eq_zero_of_natDegree_lt ((natDegree_le node f).trans_lt (Nat.lt_of_not_ge hk))
    have hz : physicalPhase node f k = 0 := dz
    rw [unpack,if_neg hk,hz]
    simpa only [Rat.cast_zero] using IntervalRat.mem_singleton 0

theorem packed_cell_valid (key : CellKey) (guard : key.check = true)
    (a : Packed) (h : ∀ f, checks key.node a f = true) :
    (cellWith key (unpack a)).Valid key :=
  cellWith_valid key guard (unpack_mem key.node a h)

end Smale7.Fast.Profile.ProfileJets.PhaseLookup
