/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeafTraceSound
import CanonicalFormula
import PhysicalMatching
import PressureCalibration
import SectorCover

noncomputable section
namespace Smale7.Fast
open SphericalLogEnergy SphericalLogEnergy.Sector Smale7.C07 LeafTrace FixedTrace
open Finset

def endpoints (b : LeafTrace.Box) : Archive.Endpoints :=
  ⟨(b.bounds.lo : ℚ) / (scale : ℚ), (b.bounds.hi : ℚ) / (scale : ℚ)⟩

def encloses (outer inner : Archive.Endpoints) : Bool :=
  decide (outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi)

theorem enlarge {a b : Archive.Endpoints} {z : ℝ} (hc : encloses b a = true)
    (hx : a.contains z) : b.contains z := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true hc
  exact ⟨(show (b.lo:ℝ) ≤ a.lo by exact_mod_cast hl).trans hx.1,
    hx.2.trans (show (a.hi:ℝ) ≤ b.hi by exact_mod_cast hu)⟩

theorem fixed_mem {a : LeafTrace.Box} {z : ℝ} (hx : (endpoints a).contains z) :
    FixedInterval.contains scale a.bounds z := by
  have hd : 0 < (scale:ℝ) := by norm_num [scale]
  change (((a.bounds.lo:ℚ)/(scale:ℚ):ℚ):ℝ) ≤ z ∧ z ≤ (((a.bounds.hi:ℚ)/(scale:ℚ):ℚ):ℝ) at hx
  push_cast at hx
  exact ⟨(div_le_iff₀ hd).mp hx.1,(le_div_iff₀ hd).mp hx.2⟩

def parameters (b : Sector.Box) (j : ℕ) : Archive.Endpoints :=
  if j=0 then ⟨b.dl,b.dh⟩ else if j=1 then ⟨b.ml,b.mh⟩ else ⟨b.wl,b.wh⟩

theorem parameter_mem {b : Sector.Box} {x : Fin 3 → ℝ}
    (hx : b.Contains (x 0) (x 1) (x 2)) (j : Fin 3) :
    (parameters b j.val).contains (x j) := by
  obtain ⟨dl,dh,ml,mh,wl,wh⟩ := hx
  fin_cases j
  · exact ⟨dl,dh⟩
  · exact ⟨ml,mh⟩
  · exact ⟨wl,wh⟩

theorem local_mem (h : CalibrationEnclosures) (i : Fin 96) (x : Fin 3 → ℝ)
    (b : Sector.Box) (hx : b.Contains (x 0) (x 1) (x 2)) (B : ℕ → LeafTrace.Box)
    (hp : ∀ j : Fin 3, encloses (endpoints (B j.val)) (parameters b j.val) = true)
    (hc : ∀ j : Fin 66, encloses (endpoints (B (3+j.val))) (layoutBounds (fullSlot i (3+j.val)-3)) = true)
    (j : ℕ) (hj : j<69) :
    FixedInterval.contains scale (B j).bounds (localPhysical h i x j) := by
  apply fixed_mem
  by_cases hl : j<3
  · rw [localPhysical,dif_pos hl]
    exact enlarge (hp ⟨j,hl⟩) (parameter_mem hx ⟨j,hl⟩)
  · rw [localPhysical,dif_neg hl]
    have hh := hc ⟨j-3,by omega⟩
    simp only [show 3+(j-3)=j by omega] at hh
    apply enlarge hh (layout_contains h ?_)
    have hi := i.isLt
    unfold fullSlot
    split_ifs <;> omega

/-- Removing the final positive Gauss weight lets a single canonical trace
enclose the integrand for a whole group of quadrature nodes. -/
theorem integrand_bound (h : CalibrationEnclosures) (x : Fin 3 → ℝ) (i : Fin 96)
    (B : ℕ → LeafTrace.Box)
    (checked : FixedTrace.check (fun j => (B j).bounds) 69 weightedNode.code = true)
    (hin : ∀ j, j<69 → FixedInterval.contains scale (B j).bounds (localPhysical h i x j)) :
    ((endpoints (B 1256)).lo : ℝ) ≤ latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node i) := by
  let v := localPhysical h i x
  let V := runReal weightedNode.code 69 v
  have hp (j : ℕ) (hj : j<69) : V j = localPhysical h i x j :=
    runReal_preserves_inputs _ _ _ hj
  have eqn := node_physical_value h i x V hp
  rw [← weighted_expansion] at eqn
  change V 44 * term1256 realArithmetic V = _ at eqn
  rw [hp 44 (by decide),(localPhysical_sample h i x).2.1] at eqn
  change Gauss.weight i * term1256 realArithmetic V = Gauss.weight i * _ at eqn
  have hterm := (term1256_correct V (nodeEquations_run v)).symm.trans
    (mul_left_cancel₀ (Gauss.weight_pos i).ne' eqn)
  have hh := LeafTrace.lower B weightedNode checked v hin (i:=1256) (by decide)
  rw [← hterm]
  simpa only [endpoints,Rat.cast_div,Rat.cast_intCast] using hh

def weightedLower (q : ℚ) (i : Fin 96) : ℚ :=
  q * (if 0 ≤ q then (Gauss.data[i.val]!).weightLo else (Gauss.data[i.val]!).weightHi)

theorem weightedLower_le {q : ℚ} {z : ℝ} (i : Fin 96) (hz : (q:ℝ) ≤ z) :
    (weightedLower q i : ℝ) ≤ Gauss.weight i*z := by
  have hw := Gauss.weight_mem i
  apply le_trans _ (mul_le_mul_of_nonneg_left hz (Gauss.weight_pos i).le)
  rw [mul_comm (Gauss.weight i)]
  unfold weightedLower
  split_ifs with h
  · push_cast
    exact mul_le_mul_of_nonneg_left hw.1.le (by exact_mod_cast h)
  · push_cast
    exact mul_le_mul_of_nonpos_left hw.2.le (by exact_mod_cast (le_of_not_ge h))

def totalLower (q : Fin 96 → ℚ) : ℚ := ∑ i,weightedLower (q i) i

def marginCheck (b : Sector.Box) (q : Fin 96 → ℚ) (m : ℚ) : Bool :=
  let s := totalLower q
  decide (0 ≤ b.wl ∧ m ≤ (if 0 ≤ s then b.wl else b.wh)*s-Archive.sector_gammaBounds.hi)

theorem margin (b : Sector.Box) (q : Fin 96 → ℚ) (m : ℚ)
    (hc : marginCheck b q m = true) (x : Fin 3 → ℝ) (hx : b.Contains (x 0) (x 1) (x 2))
    (hi : ∀ i : Fin 96,(q i : ℝ) ≤ latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node i)) :
    (m:ℝ) ≤ latticeModel.finiteAction (x 0) (x 1) (x 2) := by
  obtain ⟨hw,hm⟩ := of_decide_eq_true hc
  obtain ⟨_,_,_,_,hw₁,hw₂⟩ := hx
  have hs : ((totalLower q):ℝ) ≤ ∑ i,Gauss.weight i*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node i) := by
    rw [totalLower,Rat.cast_sum]
    exact sum_le_sum fun i _ => weightedLower_le i (hi i)
  have hc' : (m:ℝ) ≤ ((if 0 ≤ totalLower q then b.wl else b.wh):ℚ) * (totalLower q : ℝ) -
      (Archive.sector_gammaBounds.hi:ℝ) := by exact_mod_cast hm
  have hw' : 0 ≤ x 2 := (show (0:ℝ) ≤ b.wl by exact_mod_cast hw).trans hw₁
  apply hc'.trans
  apply sub_le_sub _ physicalCalibrationEnclosures.gamma.2
  apply le_trans _ (mul_le_mul_of_nonneg_left hs hw')
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right hw₁ (by exact_mod_cast h)
  · exact mul_le_mul_of_nonpos_right hw₂ (by exact_mod_cast le_of_not_ge h)

end Smale7.Fast
