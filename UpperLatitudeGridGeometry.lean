/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeGrid
import UpperLatitudeHeightSum

noncomputable section
namespace SphericalLogEnergy.Latitude.LatitudePlan
open Finset Real Set

def cap (P : LatitudePlan) (m : ℕ) : Finset (P.Row m) :=
  univ.filter (fun j => (Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true)) j.1 : Bool))

theorem capMass_nonneg (P : LatitudePlan) : 0≤P.capMass := by unfold capMass; positivity

theorem capMass_le_one (P : LatitudePlan) : P.capMass ≤ 1 := by
  have h : 2*(P.capRows:ℝ)^2 + (P.bands:ℝ)*P.areaUnits=(P.scale:ℝ)^2 := by exact_mod_cast P.total
  rw [capMass,div_le_one (sq_pos_of_pos (Nat.cast_pos.mpr P.scale_pos))]
  linarith [show (0:ℝ)≤(P.bands:ℝ)*P.areaUnits by positivity]

theorem cap_weight (P : LatitudePlan) {m : ℕ} (hm : 0<m) :
    ∑ j ∈ P.cap m, rowMass (P.mult m) (P.size m) j = P.capMass := by
  classical
  have counts : ∑ j ∈ P.cap m, P.mult m j = 2*(m*P.capRows)^2 := by
    rw [cap,sum_filter,latitude_sum_fibres,latitude_sum_split,latitude_sum_split]
    change (∑ j : Fin (m*P.capRows), ∑ _k : Fin 1, if true=true then 2*j.val+1 else 0) +
      ((∑ i : Fin P.bands, ∑ _k : Fin (m*P.rows i), if false=true then m*P.count i else 0) +
      ∑ j : (Fin (m*P.capRows))ᵒᵈ, ∑ _k : Fin 1, if true=true then 2*(OrderDual.ofDual j).val+1 else 0) = _
    simp only [if_true,Bool.false_eq_true,if_false,Fin.sum_univ_one,sum_const_zero,zero_add,odd_row_sum,south_sum]
    omega
  simp only [rowMass,←sum_div,←Nat.cast_sum,counts,size,capMass,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have mp : (m:ℝ) ≠ 0 := by positivity
  field_simp [mp] <;> ring

theorem bulk_weight (P : LatitudePlan) {m : ℕ} (hm : 0<m) :
    (∑ i : Fin P.bands, (m*P.rows i:ℕ)*(m*P.count i:ℕ) : ℕ) =
    P.size m-2*(m*P.capRows)^2 := by
  have eq (i : Fin P.bands) : (m*P.rows i)*(m*P.count i)=m^2*P.areaUnits := band_mass i
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,size,←P.total]
  rw [show (2*P.capRows^2 + P.bands*P.areaUnits)*m^2 = P.bands*(m^2*P.areaUnits)+2*(m*P.capRows)^2 by ring,
    Nat.add_sub_cancel]
  rfl

theorem left_band {P : LatitudePlan} {m : ℕ} (hm : 0<m) (i : Fin P.bands) (k : Fin (m*P.rows i)) :
    rowLeft (P.mult m) (P.size m) (atRow (band i) k) =
    P.left i.val + (k.val:ℝ)*(m*P.count i:ℕ)/(P.size m) := by
  rw [rowLeft,prefix_band]
  simp only [left,size,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  have d0 := (Nat.cast_pos.mpr P.scale_pos : (0:ℝ)<P.scale).ne'
  have m0 := (Nat.cast_pos.mpr hm : (0:ℝ)<m).ne'
  field_simp [d0,m0] <;> ring

theorem band_interval {P : LatitudePlan} {m : ℕ} (hm : 0<m) (i : Fin P.bands) (k : Fin (m*P.rows i)) :
    let j := atRow (band i) k
    P.left i.val ≤ rowLeft (P.mult m) (P.size m) j ∧
    rowLeft (P.mult m) (P.size m) j + rowMass (P.mult m) (P.size m) j ≤ P.left (i.val+1) := by
  dsimp only
  rw [left_band hm]
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  change _ + (m*P.count i:ℕ)/(P.size m:ℝ) ≤ _
  have d0 := (Nat.cast_pos (α:=ℝ)).mpr P.scale_pos
  have m0 := (Nat.cast_pos (α:=ℝ)).mpr hm
  have core : ((k.val:ℝ)+1)*(P.count i:ℝ) ≤ (m:ℝ)*P.areaUnits := by
    have k1 : (k.val:ℝ)+1 ≤ (m:ℝ)*P.rows i := by exact_mod_cast k.isLt
    have e := mul_le_mul_of_nonneg_right k1 (Nat.cast_nonneg (α:=ℝ) (P.count i))
    have h : (P.rows i:ℝ)*P.count i=P.areaUnits := by exact_mod_cast P.mass i
    rwa [mul_assoc,h] at e
  simp only [left,size,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
  field_simp [d0.ne',m0.ne']
  nlinarith only [core]

theorem density_band {P : LatitudePlan} {m : ℕ} (hm : 0<m) (i : Fin P.bands) (v : ℝ) :
    rowDensity (P.size m) (m*P.count i:ℕ) v = (P.count i:ℝ)/((P.scale:ℝ)*sqrt (v*(1-v))) := by
  have m0 := (Nat.cast_pos (α:=ℝ)).mpr hm
  have d0 := (Nat.cast_pos (α:=ℝ)).mpr P.scale_pos
  simp only [rowDensity,size,Nat.cast_mul,Nat.cast_pow]
  rw [show (P.scale:ℝ)^2*(m:ℝ)^2*v*(1-v) = ((m:ℝ)*P.scale)^2*(v*(1-v)) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (mul_pos m0 d0).le]
  by_cases hv : sqrt (v*(1-v))=0
  · simp [hv]
  · field_simp [m0.ne',d0.ne',hv] <;> ring

theorem bulk_close {P : LatitudePlan} {m : ℕ} {K η : ℝ} (hm : 0<m) (acc : P.Accurate K η)
    (j : P.Row m) (bulk : j ∉ P.cap m) (v : ℝ)
    (hv : v ∈ Ioo (rowLeft (P.mult m) (P.size m) j) (rowLeft (P.mult m) (P.size m) j + rowMass (P.mult m) (P.size m) j)) :
    |rowDensity (P.size m) (P.mult m j) v-K| ≤ η := by
  obtain ⟨a,k⟩ := j
  rcases a with j|i|j
  · exact (bulk (mem_filter.mpr ⟨mem_univ _,rfl⟩)).elim
  · have h := band_interval (P:=P) hm i k
    change |rowDensity (P.size m) (m*P.count i:ℕ) v-K| ≤ η
    rw [density_band hm]; exact acc i v ⟨h.1.trans hv.1.le,hv.2.le.trans h.2⟩
  · exact (bulk (mem_filter.mpr ⟨mem_univ _,rfl⟩)).elim

theorem polar_density {P : LatitudePlan} {m : ℕ} (hm : 0<m) (t : P.Row m) (hcap : t ∈ P.cap m) :
    1≤rowDensity (P.size m) (P.mult m t) (rowHeight (P.mult m) (P.size m) t)^2 ∧
      rowDensity (P.size m) (P.mult m t) (rowHeight (P.mult m) (P.size m) t)^2≤8 := by
  have hN := (Nat.cast_pos (α:=ℝ)).mpr (P.size_pos hm)
  have realTotal : ∑ t, (P.mult m t:ℝ) = P.size m := by exact_mod_cast P.total_mult m
  have pos (t : P.Row m) := P.sites_pos hm t.1
  have half (j : Fin (m*P.capRows)) : 2*(j.val^2 + (2*j.val+1)) ≤ P.size m := by
    have step : (j.val+1)^2 ≤ (m*P.capRows)^2 := Nat.pow_le_pow_left j.isLt _
    change _ ≤ P.scale^2*m^2
    rw [←P.total]
    nlinarith only [step,Nat.zero_le (P.bands*P.areaUnits*m^2)]
  obtain ⟨a,k⟩ := t
  rcases a with j|i|j
  · let t := atRow (P:=P) (north j) k
    apply odd_cap_row_density _ hN realTotal pos t j.val rfl (Or.inl ⟨prefix_north j k,?_⟩)
    have mid := mul_rowHeight (P.mult m) hN t
    rw [show rowPrefix (P.mult m) t=j.val^2 from prefix_north j k] at mid
    have hh : 2*((j.val:ℝ)^2+(2*j.val+1)) ≤ P.size m := by exact_mod_cast half j
    change (P.size m:ℝ)*_ = ((j.val^2:ℕ):ℝ)+((2*j.val+1:ℕ):ℝ)/2 at mid
    push_cast at mid
    apply le_of_mul_le_mul_left (a:=(P.size m:ℝ)) _ hN
    linarith [show (0:ℝ) ≤ j.val by positivity]
  · exact (Bool.false_ne_true ((mem_filter.mp hcap).2 : false = true)).elim
  · let t := atRow (P:=P) (south j) k
    let u := OrderDual.ofDual j
    have suffix := suffix_south (P:=P) j k
    apply odd_cap_row_density _ hN realTotal pos t u.val rfl (Or.inr ⟨suffix,?_⟩)
    have mid := mul_rowHeight (P.mult m) hN t
    have cnt := prefix_add_count_add_suffix (P.mult m) t
    rw [P.total_mult,show (∑ v ∈ univ.filter (t < ·), P.mult m v)=u.val^2 from suffix] at cnt
    have ht : (rowPrefix (P.mult m) t:ℝ)+(2*(u.val:ℝ)+1)+(u.val:ℝ)^2=P.size m := by exact_mod_cast cnt
    change (P.size m:ℝ)*_ = _+((2*u.val+1:ℕ):ℝ)/2 at mid
    push_cast at mid
    have hh : 2*((u.val:ℝ)^2+(2*u.val+1)) ≤ P.size m := by exact_mod_cast half u
    apply le_of_mul_le_mul_left (a:=(P.size m:ℝ)) _ hN
    linarith [show (0:ℝ)≤u.val by positivity]

end SphericalLogEnergy.Latitude.LatitudePlan
