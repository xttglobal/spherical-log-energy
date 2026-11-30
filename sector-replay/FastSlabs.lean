/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuickTrace

noncomputable section
namespace Smale7.Fast
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07 LeafTrace FixedTrace

/-- A conditional trace may intersect the value at one register with a slab.
The slab hypothesis concerns the register in the actual run. -/
def slabCheck (W : ℕ → FixedInterval) (cut start : Nat) : Program → Bool
  | [] => true
  | s::rest => (start == cut || gate W start s) && slabCheck W cut (start+1) rest

theorem slabChecked (W : ℕ → FixedInterval) (cut : Nat) (p : Program) (j : Nat) (v : Nat → ℝ)
    (hv : ∀ i, FixedInterval.contains scale (W i) (v i))
    (hc : slabCheck W cut j p = true)
    (hs : FixedInterval.contains scale (W cut) (runReal p j v cut)) :
    ∀ i, FixedInterval.contains scale (W i) (runReal p j v i) := by
  induction p generalizing j v with
  | nil => exact hv
  | cons s p ih =>
    obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp hc
    apply ih (j+1) _ ?_ ht hs
    intro i
    by_cases he : i=j
    · subst i
      rw [Function.update_self]
      by_cases hj : j=cut
      · subst j
        rw [runReal,runReal_preserves_inputs p _ _ (Nat.lt_succ_self cut),Function.update_self] at hs
        exact hs
      · apply gate_sound W v hv j s
        simpa [hj] using hg
    · simpa only [Function.update_of_ne he] using hv i

theorem slabLower (B : ℕ → LeafTrace.Box) {a b : ℕ} (p : ProgramBlock a b) {cut : ℕ}
    (hcut : cut<b) (hc : slabCheck (fun i => (B i).bounds) cut a p.code = true) (v : ℕ → ℝ)
    (hv : ∀ i, i<a → FixedInterval.contains scale (B i).bounds (v i))
    (hs : FixedInterval.contains scale (B cut).bounds (runReal p.code a v cut))
    {i : ℕ} (hi : i<b) :
    ((endpoints (B i)).lo:ℝ) ≤ runReal p.code a v i := by
  let W (j : ℕ) := (B j).bounds
  let x (j : ℕ) := if j<a then v j else (W j).lo/(scale:ℝ)
  have hd : 0 < (scale:ℝ) := by norm_num [scale]
  have hx (j : ℕ) : FixedInterval.contains scale (W j) (x j) := by
    by_cases hj : j<a
    · simpa only [x,if_pos hj] using hv j hj
    · simp only [x,if_neg hj,FixedInterval.contains,div_mul_cancel₀ _ hd.ne',le_refl,true_and]
      exact_mod_cast (B j).ordered
  have he (j : ℕ) (hj : j<b) : runReal p.code a x j = runReal p.code a v j :=
    run_agrees p.code a x v p.valid (fun j hj => by simp [x,hj]) j (p.next_eq.symm ▸ hj)
  have hh := (slabChecked W cut p.code a x hx hc ((he cut hcut).symm ▸ hs) i).1
  rw [he i hi] at hh
  simpa only [endpoints,Rat.cast_div,Rat.cast_intCast] using (div_le_iff₀ hd).mpr hh

/-- A finite sequence of closed intervals covers its union when consecutive
endpoints meet. Negative or disordered proposed slices cannot produce a gap. -/
theorem chooseSlab (f : ℕ → ℤ) (n : ℕ) (x : ℝ)
    (hl : (f 0:ℝ) ≤ x) (hu : x ≤ (f (n+1):ℝ)) :
    ∃ i : Fin (n+1), (f i.val:ℝ) ≤ x ∧ x ≤ (f (i.val+1):ℝ) := by
  induction n with
  | zero => exact ⟨0,hl,hu⟩
  | succ n ih =>
    by_cases hx : x ≤ (f (n+1):ℝ)
    · obtain ⟨i,hi⟩ := ih hx
      exact ⟨i.castSucc,hi⟩
    · exact ⟨Fin.last (n+1),(le_of_not_ge hx),hu⟩

def radiusPrefix : ProgramBlock 69 125 :=
  ⟨weightedNode.code.take 56,by decide +kernel,by decide +kernel⟩

private theorem append_run (a b : Program) (j : Nat) (v : ℕ → ℝ) :
    runReal (a++b) j v = runReal b (j+a.length) (runReal a j v) := by
  induction a generalizing j v with
  | nil => simp [runReal]
  | cons s a ih =>
    simp only [List.cons_append,runReal,List.length_cons]
    rw [ih,show j+1+a.length=j+(a.length+1) by omega]

theorem radius_register (v : ℕ → ℝ) :
    runReal weightedNode.code 69 v 124 = runReal radiusPrefix.code 69 v 124 := by
  conv_lhs => rw [← List.take_append_drop 56 weightedNode.code,append_run]
  exact runReal_preserves_inputs _ _ _ (radiusPrefix.next_eq.symm ▸ (by decide : 124 < 125))

/-- Numerically certify only the prefix needed to determine the span of the
cut. The remaining gates are evaluated separately in each radial slab. -/
theorem radius_mem (B : ℕ → LeafTrace.Box) (hc : Quick.check B 69 radiusPrefix.code = true)
    (v : ℕ → ℝ) (hv : ∀ j, j<69 → FixedInterval.contains scale (B j).bounds (v j)) :
    FixedInterval.contains scale (B 124).bounds (runReal weightedNode.code 69 v 124) := by
  rw [radius_register]
  exact (Quick.sound B _ _ v hv radiusPrefix.valid hc).2 124
    (radiusPrefix.next_eq.symm ▸ (by decide : 124 < 125))

theorem slicedLower {n : ℕ} (cuts : ℕ → ℤ) (pre : ℕ → LeafTrace.Box)
    (slabs : Fin (n+1) → ℕ → LeafTrace.Box) (q : ℚ)
    (edge : cuts 0 ≤ (pre 124).bounds.lo ∧ (pre 124).bounds.hi ≤ cuts (n+1))
    (tile : ∀ k, ((slabs k) 124).bounds.lo ≤ cuts k.val ∧
      cuts (k.val+1) ≤ ((slabs k) 124).bounds.hi ∧ q ≤ (endpoints ((slabs k) 1256)).lo)
    (hpre : Quick.check pre 69 radiusPrefix.code = true)
    (hsl : ∀ k, slabCheck (fun j => ((slabs k) j).bounds) 124 69 weightedNode.code = true)
    (v : ℕ → ℝ) (hp : ∀ j, j<69 → FixedInterval.contains scale (pre j).bounds (v j))
    (hs : ∀ k j, j<69 → FixedInterval.contains scale ((slabs k) j).bounds (v j)) :
    (q:ℝ) ≤ runReal weightedNode.code 69 v 1256 := by
  obtain ⟨lo,hi⟩ := radius_mem pre hpre v hp
  obtain ⟨k,hl,hu⟩ := chooseSlab cuts n _ ((show (cuts 0:ℝ) ≤ (pre 124).bounds.lo by exact_mod_cast edge.1).trans lo)
    (hi.trans (show ((pre 124).bounds.hi:ℝ) ≤ cuts (n+1) by exact_mod_cast edge.2))
  obtain ⟨h₁,h₂,hq⟩ := tile k
  have hr : FixedInterval.contains scale ((slabs k) 124).bounds (runReal weightedNode.code 69 v 124) :=
    ⟨(show (((slabs k) 124).bounds.lo:ℝ) ≤ cuts k.val by exact_mod_cast h₁).trans hl,
     hu.trans (show (cuts (k.val+1):ℝ) ≤ ((slabs k) 124).bounds.hi by exact_mod_cast h₂)⟩
  exact (show (q:ℝ) ≤ (endpoints ((slabs k) 1256)).lo by exact_mod_cast hq).trans
    (slabLower (slabs k) weightedNode (by decide : 124<1258) (hsl k) v (hs k) hr (i:=1256) (by decide))

end Smale7.Fast
