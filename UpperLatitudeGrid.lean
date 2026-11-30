/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeOrderedSums
import UpperLatitudePlan
import Mathlib.Data.Finset.Sort

noncomputable section
namespace SphericalLogEnergy.Latitude.LatitudePlan
open Finset Real Set

/-- Each cap polygon is a one-row run. The southern cap is enumerated from
its pole in the dual order, so that the complete grid increases in height. -/
abbrev Label (P : LatitudePlan) (m : ℕ) :=
  Fin (m*P.capRows) ⊕ₗ (Fin P.bands ⊕ₗ (Fin (m*P.capRows))ᵒᵈ)

def runLength (P : LatitudePlan) (m : ℕ) : P.Label m → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun i => m*P.rows i) (fun _ => 1))

def sites (P : LatitudePlan) (m : ℕ) : P.Label m → ℕ :=
  Sum.elim (fun i => 2*i.val+1)
    (Sum.elim (fun i => m*P.count i) (fun i => 2*(OrderDual.ofDual i).val+1))

abbrev Row (P : LatitudePlan) (m : ℕ) := Σₗ i : P.Label m, Fin (P.runLength m i)
def mult (P : LatitudePlan) (m : ℕ) (j : P.Row m) := P.sites m j.1
def group (P : LatitudePlan) (m : ℕ) (j : P.Row m) : Fin (Fintype.card (P.Label m)) :=
  (Fintype.orderIsoFinOfCardEq (P.Label m) rfl).symm j.1
def phase (P : LatitudePlan) (m : ℕ) (j : P.Row m) := j.2.val

theorem group_eq {P : LatitudePlan} {m : ℕ} (i j : P.Row m) :
    P.group m i = P.group m j ↔ i.1=j.1 :=
  (Fintype.orderIsoFinOfCardEq (P.Label m) rfl).symm.injective.eq_iff

theorem group_mono (P : LatitudePlan) (m : ℕ) : Monotone (P.group m) := by
  intro i j h
  apply (Fintype.orderIsoFinOfCardEq (P.Label m) rfl).symm.monotone
  rcases Sigma.Lex.le_def.mp h with hij|⟨hij,_⟩
  · exact hij.le
  · exact hij.le

theorem same_mult {P : LatitudePlan} {m : ℕ} (i j : P.Row m) (h : P.group m i=P.group m j) :
    P.mult m i=P.mult m j := congrArg (P.sites m) ((group_eq i j).mp h)

theorem same_phase {P : LatitudePlan} {m : ℕ} (i j : P.Row m) (h : i<j) (e : P.group m i=P.group m j) :
    P.phase m i ≤ P.phase m j := by
  obtain ⟨a,k⟩ := i
  obtain ⟨b,l⟩ := j
  have eq : a=b := (group_eq _ _).mp e
  subst b
  have h' : k<l := by simpa [Sigma.Lex.lt_def] using h
  exact h'.le

def north {P : LatitudePlan} {m : ℕ} (j : Fin (m*P.capRows)) : P.Label m := toLex (.inl j)
def band {P : LatitudePlan} {m : ℕ} (i : Fin P.bands) : P.Label m := toLex (.inr (toLex (.inl i)))
def south {P : LatitudePlan} {m : ℕ} (j : (Fin (m*P.capRows))ᵒᵈ) : P.Label m := toLex (.inr (toLex (.inr j)))
def atRow {P : LatitudePlan} {m : ℕ} (a : P.Label m) (k : Fin (P.runLength m a)) : P.Row m :=
  toLex ⟨a,k⟩
def size (P : LatitudePlan) (m : ℕ) := P.scale^2*m^2

theorem size_pos (P : LatitudePlan) {m : ℕ} (hm : 0<m) : 0<P.size m := by
  have := P.scale_pos
  dsimp [size]; positivity

theorem sites_pos (P : LatitudePlan) {m : ℕ} (hm : 0<m) (a : P.Label m) : 0<P.sites m a := by
  rcases a with j|i|j
  · exact Nat.succ_pos _
  · exact Nat.mul_pos hm (P.count_pos i)
  · exact Nat.succ_pos _

theorem north_mass {P : LatitudePlan} {m : ℕ} (j : Fin (m*P.capRows)) :
    P.runLength m (north j)*P.sites m (north j) = 2*j.val+1 := Nat.one_mul _
theorem south_mass {P : LatitudePlan} {m : ℕ} (j : (Fin (m*P.capRows))ᵒᵈ) :
    P.runLength m (south j)*P.sites m (south j) = 2*(OrderDual.ofDual j).val+1 := Nat.one_mul _
theorem band_mass {P : LatitudePlan} {m : ℕ} (i : Fin P.bands) :
    P.runLength m (band i)*P.sites m (band i) = m^2*P.areaUnits := by
  change (m*P.rows i)*(m*P.count i) = _
  rw [←P.mass i]; ring

theorem south_sum (q : ℕ) : ∑ j : (Fin q)ᵒᵈ, (2*(OrderDual.ofDual j).val+1) = q^2 :=
  odd_row_sum q

theorem total_mult (P : LatitudePlan) (m : ℕ) : ∑ j, P.mult m j = P.size m := by
  rw [latitude_sum_fibres]
  change (∑ a : P.Label m, ∑ _k : Fin (P.runLength m a), P.sites m a) = _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [latitude_sum_split,latitude_sum_split]
  let w := fun a : P.Label m => P.runLength m a*P.sites m a
  change (∑ j, w (north j)) + ((∑ i, w (band i)) + ∑ j, w (south j)) = _
  dsimp only [w]
  simp only [north_mass,south_mass,band_mass,odd_row_sum,south_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  dsimp only [size]
  rw [←P.total]; ring

theorem prefix_at {P : LatitudePlan} {m : ℕ} (a : P.Label m) (k : Fin (P.runLength m a)) :
    rowPrefix (P.mult m) (atRow a k) =
      rowPrefix (fun b => P.runLength m b*P.sites m b) a + k.val*P.sites m a := by
  rw [atRow,latitude_fibre_prefix]
  change rowPrefix (fun b => ∑ _ : Fin (P.runLength m b), P.sites m b) a +
    rowPrefix (fun _ : Fin (P.runLength m a) => P.sites m a) k = _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,constant_prefix]

theorem prefix_north {P : LatitudePlan} {m : ℕ} (j : Fin (m*P.capRows)) (k : Fin (P.runLength m (north j))) :
    rowPrefix (P.mult m) (atRow (north j) k) = j.val^2 := by
  have kz : k.val = 0 := by have := k.isLt; change _ < 1 at this; omega
  rw [prefix_at,kz,zero_mul,add_zero]
  dsimp only [north]; rw [latitude_prefix_inl]
  change rowPrefix (fun b => P.runLength m (north b)*P.sites m (north b)) j = _
  simpa only [north_mass] using (odd_prefix j)

theorem prefix_band {P : LatitudePlan} {m : ℕ} (i : Fin P.bands) (k : Fin (m*P.rows i)) :
    rowPrefix (P.mult m) (atRow (band i) k) =
    (m*P.capRows)^2 + i.val*(m^2*P.areaUnits) + k.val*(m*P.count i) := by
  rw [prefix_at]
  congr 1
  dsimp only [band]
  rw [latitude_prefix_inr,latitude_prefix_inl]
  change (∑ j, P.runLength m (north j)*P.sites m (north j)) +
    rowPrefix (fun a => P.runLength m (band a)*P.sites m (band a)) i = _
  simp only [north_mass,band_mass,odd_row_sum,constant_prefix]

/-- Southern cumulative counts are again consecutive squares when traversed
from the pole. -/
theorem suffix_south {P : LatitudePlan} {m : ℕ} (j : (Fin (m*P.capRows))ᵒᵈ)
    (k : Fin (P.runLength m (south j))) :
    (∑ t ∈ univ.filter (atRow (south j) k < ·), P.mult m t) = (OrderDual.ofDual j).val^2 := by
  classical
  rw [sum_filter,latitude_sum_fibres,latitude_sum_split,latitude_sum_split]
  have less (b : P.Label m) (l : Fin (P.runLength m b)) (hb : b < south j) :
      ¬atRow (south j) k < atRow b l := by
    exact (Sigma.Lex.lt_def.mpr (Or.inl hb) : atRow b l < atRow (south j) k).asymm
  have hn (b : Fin (m*P.capRows)) : north b < south j := Sum.Lex.inl_lt_inr .. 
  have hb (b : Fin P.bands) : band b < south j := Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr ..)
  have hs (b : (Fin (m*P.capRows))ᵒᵈ) (l : Fin (P.runLength m (south b))) :
      atRow (south j) k < atRow (south b) l ↔ OrderDual.ofDual b < OrderDual.ofDual j := by
    change atRow (south j) k < atRow (south b) l ↔ j < b
    rcases lt_trichotomy j b with h|h|h
    · exact iff_of_true (Sigma.Lex.lt_def.mpr (.inl (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mpr h)))) h
    · subst b
      have kl : k=l := Subsingleton.elim (α:=Fin 1) _ _
      simp [kl]
    · exact iff_of_false (less _ l (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inr_lt_inr_iff.mpr h))) h.asymm
  change (∑ b, ∑ l, if atRow (south j) k < atRow (north b) l then _ else _) +
    ((∑ b, ∑ l, if atRow (south j) k < atRow (band b) l then _ else _) +
    (∑ b, ∑ l, if atRow (south j) k < atRow (south b) l then _ else _)) = _
  simp only [fun b l => less _ l (hn b),fun b l => less _ l (hb b),hs,if_false,sum_const_zero,zero_add]
  change (∑ b : (Fin (m*P.capRows))ᵒᵈ, ∑ _l : Fin 1, if OrderDual.ofDual b < OrderDual.ofDual j then 2*(OrderDual.ofDual b).val+1 else 0) = _
  simp only [Fin.sum_univ_one]
  change (∑ b : Fin (m*P.capRows), if b < OrderDual.ofDual j then 2*b.val+1 else 0) = _
  rw [←sum_filter]; exact odd_prefix _

end SphericalLogEnergy.Latitude.LatitudePlan
