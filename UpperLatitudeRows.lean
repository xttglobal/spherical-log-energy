/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeRowEnergy

noncomputable section
namespace SphericalLogEnergy.Latitude
open Real Finset

/-- The orientation is from the outer row x to the inner row y. -/
def rowCorrection (n d : ℕ) (x y : ℝ) :=
  log (1-(-1:ℝ)^d*exp (-(n:ℝ)*(logLatitude y-logLatitude x)))

def rowBaseline {ι : Type*} [Fintype ι] [LinearOrder ι] (n : ι → ℕ) (x : ι → ℝ) : ℝ :=
  (∑ i, (-(n i:ℝ)*log (n i) - (n i:ℝ)*((n i:ℝ)-1)*log (meanChord (x i) (x i)))) -
    2*∑ j, ∑ i ∈ univ.filter (· < j), (n i:ℝ)*(n j:ℝ)*log (meanChord (x i) (x j))

def indexedRunCorrection {ι : Type*} [Fintype ι] [LinearOrder ι] {b : ℕ} (n : ι → ℕ) (x : ι → ℝ) (group : ι → Fin b) (phase : ι → ℕ) : ℝ :=
  ∑ j, ∑ i ∈ univ.filter (· < j), if group i=group j then (n j:ℝ)*rowCorrection (n j) (phase j-phase i) (x i) (x j) else 0

private theorem same_row {b n : ℕ} (p : Point) (g : Fin b) (i : ℕ) (hn : 0<n)
    {x : ℝ} (hx : 0<x) (h1 : x<1) :
    (∑ u : Fin n, ∑ v : Fin n, blockCost p g g (site i x u) (site i x v)) =
    -(n:ℝ)*log n - (n:ℝ)*((n:ℝ)-1)*log (meanChord x x) := by
  simp only [blockCost,if_true,site_self_energy hn p i hx h1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  ring

private theorem height_positive {x : ℝ} (hx : 0<x) (h1 : x<1) : 0<heightRadius x :=
  latitudeRadius_pos (by linarith) (by linarith)

private theorem two_rows {b n m : ℕ} (p : Point) (gi gj : Fin b) (hg : gi≤gj)
    (hn : 0<n) (hm : 0<m) (equal : gi=gj → n=m) (i j : ℕ) (hij : gi=gj → i≤j)
    {x y : ℝ} (hx : 0<x) (hxy : x<y) (hy : y<1) :
    (∑ u : Fin n, ∑ v : Fin m, blockCost p gi gj (site i x u) (site j y v)) =
      -(n:ℝ)*(m:ℝ)*log (meanChord x y) -
      (if gi=gj then (m:ℝ)*rowCorrection m (j-i) x y else 0) := by
  classical
  by_cases he : gi=gj
  · obtain rfl := equal he
    have eqj : i+(j-i)=j := by have := hij he; omega
    have each (u : Fin n) := site_cross_energy hn p i (j-i) hx hxy hy u
    simp only [eqj] at each
    simp only [blockCost,he,if_true,each,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,rowCorrection]
    ring
  · have hlt := lt_of_le_of_ne hg he
    have hx1 := hxy.trans hy
    have hy0 := hx.trans hxy
    have val (u : Fin n) (v : Fin m) : outerEnergy (site j y v) (site i x u) = -log (meanChord x y) := by
      have wu : ‖site i x u‖ = heightRadius x := site_norm hn i u.val (height_positive hx hx1)
      have wv : ‖site j y v‖ = heightRadius y := site_norm hm j v.val (height_positive hy0 hy)
      change -log (2/(chartScale (site j y v)*chartScale (site i x u))*‖site i x u‖) = _
      rw [show ‖site i x u‖=heightRadius x from wu,mul_comm (chartScale (site j y v)),
        height_chord_scale hx hx1 hy0 hy wu wv]
    simp only [blockCost,if_neg he,if_pos hlt,val,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_zero]
    ring

private theorem square_sum {ι : Type*} [Fintype ι] [LinearOrder ι] (H : ι → ι → ℝ) (sym : ∀ i j, H i j=H j i) :
    (∑ i, ∑ j, H i j) = (∑ i, H i i) + 2*∑ j, ∑ i ∈ univ.filter (· < j), H i j := by
  classical
  let f (i j : ι) := if i < j then H i j else 0
  have eq (i j : ι) : H i j = (if j=i then H i i else 0) + f i j+f j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,h.ne.symm,h.asymm]
    · simp [f,h]
    · simp [f,h,h.ne,h.asymm,sym j i]
  have lo (j : ι) : (∑ i, f i j) = ∑ i ∈ univ.filter (· < j), H i j := by
    change (∑ i, if i < j then H i j else 0) = _
    rw [sum_filter]
  calc
    _ = ∑ i, ∑ j, ((if j=i then H i i else 0)+f i j+f j i) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => eq i j
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true]
      rw [sum_comm (f:=f)]
      simp_rw [lo]
      ring

/-- A genuine finite physical competitor. Counts need only be constant on each
ordered run. Singleton runs cover the polar rows. -/
theorem minimum_le_row_formula_for_phase {ι : Type*} [Fintype ι] [LinearOrder ι] {b : ℕ} (p : Point) (n : ι → ℕ) (hn : ∀ i, 0<n i)
    (x : ι → ℝ) (hx : ∀ i, 0<x i ∧ x i<1) (order : StrictMono x)
    (group : ι → Fin b) (mono : Monotone group) (equal : ∀ i j, group i=group j → n i=n j)
    (phase : ι → ℕ) (phaseOrder : ∀ i j, i<j → group i=group j → phase i ≤ phase j) :
    minimumEnergy (∑ i, n i) ≤ rowBaseline n x - 2*indexedRunCorrection n x group phase := by
  classical
  let V := (i : ι) × Fin (n i)
  let z (t : V) := site (phase t.1) (x t.1) t.2
  let g (t : V) := group t.1
  have norm_site (t : V) : ‖z t‖ = heightRadius (x t.1) :=
    site_norm (hn t.1) _ _ (height_positive (hx _).1 (hx _).2)
  have radii : StrictAnti (fun i => heightRadius (x i)) := fun i j hij =>
    heightRadius_strict (hx i).1 (order hij) (hx j).2
  have card : Fintype.card V = ∑ i, n i := by simp [V,Fintype.card_sigma]
  have bound := upper_by_block_cost p g z (fun t => norm_ne_zero_iff.mp ((norm_site t).trans_ne (height_positive (hx _).1 (hx _).2).ne'))
    (fun ⟨i,u⟩ ⟨j,v⟩ _ he => by
      have h : i=j := radii.injective ((norm_site ⟨i,u⟩).symm.trans ((congrArg norm he).trans (norm_site ⟨j,v⟩)))
      subst j
      exact congrArg (Sigma.mk i) (site_injective (hn i) (phase i) (hx _).1 (hx _).2 he))
    (fun t w ne h => ne (congrArg group (radii.injective ((norm_site t).symm.trans (h.trans (norm_site w))))))
  rw [card] at bound
  apply bound.trans_eq
  let H (i j : ι) := ∑ u : Fin (n i), ∑ v : Fin (n j),
    blockCost p (group i) (group j) (site (phase i) (x i) u) (site (phase j) (x j) v)
  have split : (∑ t : V, ∑ w : V, blockCost p (g t) (g w) (z t) (z w)) = ∑ i,∑ j,H i j := by
    have inner (t : V) : (∑ w : V, blockCost p (g t) (g w) (z t) (z w)) =
        ∑ j : ι, ∑ v : Fin (n j), blockCost p (g t) (group j) (z t) (site (phase j) (x j) v) :=
      Fintype.sum_sigma _
    simp_rw [inner]
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => sum_comm
  have sym (i j) : H i j=H j i := by
    dsimp only [H]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => blockCost_swap ..
  rw [split,square_sum H sym]
  have diag (i : ι) : H i i = -(n i:ℝ)*log (n i) - (n i:ℝ)*((n i:ℝ)-1)*log (meanChord (x i) (x i)) :=
    same_row p (group i) (phase i) (hn i) (hx i).1 (hx i).2
  have crossSum (j : ι) : (∑ i ∈ univ.filter (· < j), H i j) =
      -(∑ i ∈ univ.filter (· < j), (n i:ℝ)*(n j:ℝ)*log (meanChord (x i) (x j))) -
       ∑ i ∈ univ.filter (· < j), if group i=group j then
          (n j:ℝ)*rowCorrection (n j) (phase j-phase i) (x i) (x j) else 0 := by
    rw [←sum_neg_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hij : i<j := (mem_filter.mp hi).2
    simpa only [neg_mul] using two_rows p (group i) (group j) (mono hij.le)
      (hn i) (hn j) (equal i j) (phase i) (phase j) (phaseOrder i j hij) (hx i).1 (order hij) (hx j).2
  simp only [diag,crossSum,rowBaseline,indexedRunCorrection,sum_sub_distrib,sum_neg_distrib]
  ring

abbrev runCorrection {s b : ℕ} (n : Fin s → ℕ) (x : Fin s → ℝ) (group : Fin s → Fin b) :=
  indexedRunCorrection n x group Fin.val

theorem minimum_le_row_formula {s b : ℕ} (p : Point) (n : Fin s → ℕ) (hn : ∀ i, 0<n i)
    (x : Fin s → ℝ) (hx : ∀ i, 0<x i ∧ x i<1) (order : StrictMono x)
    (group : Fin s → Fin b) (mono : Monotone group) (equal : ∀ i j, group i=group j → n i=n j) :
    minimumEnergy (∑ i, n i) ≤ rowBaseline n x - 2*runCorrection n x group :=
  minimum_le_row_formula_for_phase p n hn x hx order group mono equal Fin.val (fun _ _ h _ => h.le)

end SphericalLogEnergy.Latitude
