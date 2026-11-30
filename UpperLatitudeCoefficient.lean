/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeGridTrace
import UpperLatitudeHeightEnergy
import UpperLatitudeDeletion

noncomputable section
namespace SphericalLogEnergy.Latitude
open Filter Finset Real Set LatitudePlan
open scoped Topology

theorem rowWeight_tsum_nonneg : 0≤∑' k,rowWeight k := tsum_nonneg fun k => by unfold rowWeight; positivity

theorem LatitudePlan.total_bulk_weight (P : LatitudePlan) (m : ℕ) :
    (∑ i : Fin P.bands, ((m*P.count i:ℕ):ℝ)*(m*P.rows i:ℕ)) =
      (P.size m:ℝ)*(1-P.capMass) := by
  have per (i : Fin P.bands) : ((m*P.count i:ℕ):ℝ)*(m*P.rows i:ℕ) = (m:ℝ)^2*P.areaUnits := by
    have h : (m*P.rows i)*(m*P.count i)=m^2*P.areaUnits := band_mass i
    rw [mul_comm]; exact_mod_cast h
  rw [sum_congr rfl (fun i _ => per i)]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,size,capMass,Nat.cast_mul,Nat.cast_pow]
  have d0 := (Nat.cast_pos.mpr P.scale_pos : (0:ℝ)<P.scale).ne'
  have eq : 2*(P.capRows:ℝ)^2+(P.bands:ℝ)*P.areaUnits=(P.scale:ℝ)^2 := by exact_mod_cast P.total
  field_simp [d0]
  nlinarith only [congrArg (fun z : ℝ => (m:ℝ)^2*z) eq,
    congrArg (fun z : ℝ => (P.scale:ℝ)^2*(m:ℝ)^2*z) eq]

theorem LatitudePlan.correction_eventual (P : LatitudePlan) {η μ : ℝ} (e0 : 0≤η) (small : η≤1)
    (acc : P.Accurate latitudeDensity η) (tol : 0<μ) :
    ∀ᶠ m : ℕ in atTop, (1-P.capMass)*(triangularTrace-μ-aspectError η*(∑' d,rowWeight d)) ≤
      indexedRunCorrection (P.mult m) (rowHeight (P.mult m) (P.size m)) (P.group m) (P.phase m)/(P.size m) := by
  have stage := staggered_run_limit.eventually_const_lt (show triangularTrace-μ<triangularTrace by linarith)
  obtain ⟨L0,hL⟩ := eventually_atTop.mp stage
  filter_upwards [eventually_ge_atTop (max 1 L0)] with m hm
  have m0 : 0<m := by omega
  have N0 := (Nat.cast_pos (α:=ℝ)).mpr (P.size_pos m0)
  let A := triangularTrace-μ-aspectError η*(∑' d,rowWeight d)
  let x := rowHeight (P.mult m) (P.size m)
  have δ0 : 0≤aspectError η := by unfold aspectError; have := latitudeDensity_gt_three; positivity
  have bound (i : Fin P.bands) :
      ((m*P.count i:ℕ):ℝ)*(m*P.rows i:ℕ)*A ≤
      (m*P.count i:ℕ)*runSum (m*P.count i) (fun k => x (atRow (band i) k)) := by
    let L := m*P.rows i
    have rows := P.rows_pos i
    have LL : m≤L := Nat.le_mul_of_pos_right m rows
    have lpos := (Nat.cast_pos (α:=ℝ)).mpr (m0.trans_le LL)
    have q := hL L (le_trans (by omega : L0≤m) LL)
    change triangularTrace-μ < (L:ℝ)⁻¹*triangularSum L at q
    rw [←div_eq_inv_mul,lt_div_iff₀ lpos] at q
    have s := run_trace_lower (fun k => x (atRow (band i) k)) δ0 (band_step m0 e0 small acc i)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change (L:ℝ)*A ≤ _
    apply le_trans _ s
    change (L:ℝ)*A ≤ triangularSum L-(L:ℝ)*aspectError η*(∑' d,rowWeight d)
    dsimp only [A]; linarith only [q.le]
  rw [le_div_iff₀ N0,correction_bulk]
  have h := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [←sum_mul,P.total_bulk_weight] at h
  change (1-P.capMass)*A*(P.size m:ℝ) ≤ _
  simpa only [mul_comm,mul_left_comm,mul_assoc] using h

theorem LatitudePlan.normalized_eventual (P : LatitudePlan) (p : Point) {η : ℝ} (e0 : 0<η) (small : η≤1)
    (acc : P.Accurate latitudeDensity η) :
    ∀ᶠ m : ℕ in atTop, normalizedCoefficient (P.size m) ≤ bhs +
      η*(5*latitudeDensity/48+2/latitudeDensity) +
      P.capMass*(2/3+|log latitudeDensity|) +
      2*(P.capMass*|triangularTrace|+η+aspectError η*(∑' d,rowWeight d)) := by
  filter_upwards [P.correction_eventual e0.le small acc e0,eventually_ge_atTop 1] with m correction hm
  have m0 : 0<m := hm
  have N0 := P.size_pos m0
  have pos (i : P.Row m) := P.sites_pos m0 i.1
  have realTotal : ∑ i, (P.mult m i:ℝ)=P.size m := by exact_mod_cast P.total_mult m
  have K := latitudeDensity_gt_three
  have physical := normalizedCoefficient_le_height_for_phase p (P.mult m) N0 (P.total_mult m) pos
    (P.group m) (P.group_mono m) same_mult (P.phase m) same_phase
  have ht := height_coefficient_upper (P.mult m) (Nat.cast_pos.mpr N0) realTotal pos (P.cap m)
    (show 0<latitudeDensity-η by linarith) (P.bulk_close m0 acc) (P.polar_density m0)
  dsimp only at ht
  rw [P.cap_weight m0] at ht
  have herr := height_cost_error (show 0<latitudeDensity by linarith) e0.le
    (show η≤latitudeDensity/2 by linarith) ⟨P.capMass_nonneg,P.capMass_le_one⟩
  have loss := mul_le_mul_of_nonneg_left (le_abs_self triangularTrace) P.capMass_nonneg
  have smallLoss := mul_nonneg P.capMass_nonneg e0.le
  have aspectPos : 0≤aspectError η := by unfold aspectError; positivity
  have aspectLoss := mul_nonneg P.capMass_nonneg (mul_nonneg aspectPos rowWeight_tsum_nonneg)
  have ref : log 2-log latitudeDensity+latitudeDensity^2/24-2*triangularTrace=bhs := staggered_coefficient
  rw [mul_div_assoc] at physical
  linarith only [physical,ht,herr,correction,loss,smallLoss,aspectLoss,ref]

end SphericalLogEnergy.Latitude

namespace SphericalLogEnergy
open Real Filter Latitude
open scoped Topology

/-- The staggered latitude configurations attain the triangular coefficient from above
at every sufficiently large cardinality, in ordered-pair chordal normalization. -/
theorem beterminSandierUpper : BeterminSandierUpper := by
  intro ε he
  let K := latitudeDensity
  let T := ∑' d,rowWeight d
  let H := 5*K/48+2/K
  let C := 2/3+|log K|
  let B := H+C+2*(|triangularTrace|+1+(2*K+1)/2*T)
  have K0 : 0<K := lt_trans (by norm_num) latitudeDensity_gt_three
  have T0 : 0≤T := rowWeight_tsum_nonneg
  have H0 : 0≤H := by dsimp [H]; positivity
  have C0 : 0≤C := by dsimp [C]; positivity
  have B0 : 0≤B := by dsimp only [B]; positivity
  let t := min 1 (ε/(2*(B+1)))
  have t0 : 0<t := lt_min (by norm_num) (div_pos he (by linarith))
  have t1 : t≤1 := min_le_left .. 
  have budget : t*B≤ε/2 := by
    have h := (le_div_iff₀ (show (0:ℝ)<2*(B+1) by linarith)).mp (min_le_right 1 (ε/(2*(B+1))))
    change t*(2*(B+1)) ≤ ε at h
    linarith only [h,t0.le]
  obtain ⟨P,cap,acc⟩ := exists_accurate_latitude_plan K0 t0 t0
  obtain ⟨p,hp⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one : (Metric.sphere (0:Space) 1).Nonempty)
  have slab := P.normalized_eventual ⟨p,hp⟩ t0 t1 acc
  have aspect : aspectError t ≤ t*((2*K+1)/2) := by
    unfold aspectError
    change t*(2*K+t)/2 ≤ _
    nlinarith only [mul_nonneg t0.le (sub_nonneg.mpr t1)]
  have quad : ∀ᶠ m : ℕ in atTop, normalizedCoefficient (P.scale^2*m^2) ≤ bhs+ε/2 := by
    filter_upwards [slab] with m bound
    apply bound.trans
    have c1 := mul_le_mul_of_nonneg_right cap.le C0
    have c2 := mul_le_mul_of_nonneg_right cap.le (abs_nonneg triangularTrace)
    have a2 := mul_le_mul_of_nonneg_right aspect T0
    change bhs+t*H+P.capMass*C+2*(P.capMass*|triangularTrace|+t+aspectError t*T) ≤ bhs+ε/2
    dsimp only [B] at budget
    linarith only [c1,c2,a2,budget]
  have full := upper_from_quadratic_cardinalities (P.scale^2) (pow_pos P.scale_pos _) (bhs+ε/2) quad (half_pos he)
  simpa only [add_assoc,add_halves] using full

end SphericalLogEnergy
