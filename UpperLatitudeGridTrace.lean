/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UpperLatitudeGridGeometry
import UpperLatitudeRows
import UpperLatitudeRunStability
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
namespace SphericalLogEnergy.Latitude
open Real Finset Set Filter
open scoped Topology

def runSum {L : ℕ} (n : ℕ) (x : Fin L → ℝ) :=
  ∑ k, ∑ h ∈ univ.filter (· < k), rowCorrection n (k.val-h.val) (x h) (x k)

theorem runSum_one (n : ℕ) (x : Fin 1 → ℝ) : runSum n x=0 := by simp [runSum,Fin.sum_univ_one]

/-- Earlier row positions give each separation from one to k once. -/
theorem separation_sum {L : ℕ} (k : Fin L) (f : ℕ → ℝ) :
    (∑ h ∈ univ.filter (· < k), f (k.val-h.val)) = ∑ s ∈ range k.val, f (s+1) := by
  rw [sum_filter]
  change (∑ h : Fin L, if h.val<k.val then f (k.val-h.val) else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun h => if h<k.val then f (k.val-h) else 0),←sum_filter]
  rw [show (range L).filter (· < k.val) = range k.val by
    ext h; simp only [mem_filter,Finset.mem_range]; omega]
  rw [←sum_range_reflect (fun s => f (s+1)) k.val]
  apply sum_congr rfl
  intro h hh
  have := Finset.mem_range.mp hh
  congr 1; omega

def triangularSum (L : ℕ) := ∑ j ∈ range L, ∑ h ∈ range j, log (1-Triangular.nome^(h+1))
def triangularTrace := ∑' h : ℕ, log (1-Triangular.nome^(h+1))
def aspectError (η : ℝ) := η*(2*latitudeDensity+η)/2

theorem latitudeDensity_gt_three : 3 < latitudeDensity := by
  have hn : 0≤latitudeDensity := by unfold latitudeDensity Triangular.spacing; positivity
  have h3 : (3:ℝ)/2 < sqrt 3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3),sqrt_nonneg (3:ℝ)]
  have e := mul_lt_mul_of_pos_left h3 pi_pos
  nlinarith [latitudeDensity_sq,pi_gt_three]

theorem run_trace_lower {L n : ℕ} (x : Fin L → ℝ) {δ : ℝ} (d0 : 0≤δ)
    (step : ∀ k h : Fin L, h<k →
      log (1-Triangular.nome^(k.val-h.val))-δ*rowWeight (k.val-h.val) ≤ rowCorrection n (k.val-h.val) (x h) (x k)) :
    triangularSum L - (L:ℝ)*δ*(∑' d, rowWeight d) ≤ runSum n x := by
  let ref (d : ℕ) := log (1-Triangular.nome^d)
  have weights (k : Fin L) : ∑ h ∈ univ.filter (· < k), rowWeight (k.val-h.val) ≤ ∑' d, rowWeight d := by
    rw [separation_sum]
    have pos (d : ℕ) : 0≤rowWeight d := by unfold rowWeight; positivity
    have b := summable_rowWeight.sum_le_tsum (range (k.val+1)) (fun d _ => pos d)
    rw [sum_range_succ'] at b
    linarith [pos 0]
  have one (k : Fin L) : (∑ s ∈ range k.val, ref (s+1)) - δ*(∑' d, rowWeight d) ≤
      ∑ h ∈ univ.filter (· < k), rowCorrection n (k.val-h.val) (x h) (x k) := by
    apply le_trans _ (sum_le_sum (fun h hh => step k h (mem_filter.mp hh).2))
    rw [sum_sub_distrib,←mul_sum,←separation_sum k ref]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (weights k) d0) _
  have all := sum_le_sum (s:=univ) (fun k _ => one k)
  rw [sum_sub_distrib,Fin.sum_univ_eq_sum_range (fun j => ∑ s ∈ range j,ref (s+1))] at all
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  simpa only [triangularSum,ref,runSum,mul_assoc] using all

namespace LatitudePlan

theorem correction_runs (P : LatitudePlan) (m : ℕ) (x : P.Row m → ℝ) :
    indexedRunCorrection (P.mult m) x (P.group m) (P.phase m) =
      ∑ a : P.Label m, (P.sites m a:ℝ)*runSum (P.sites m a) (fun k => x (atRow a k)) := by
  classical
  rw [indexedRunCorrection,latitude_sum_fibres]
  refine sum_congr rfl fun a _ => ?_
  rw [runSum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_filter,latitude_sum_fibres]
  rw [sum_eq_single a]
  · rw [mul_sum,sum_filter]
    refine sum_congr rfl fun h _ => ?_
    have same : P.group m (atRow a h) = P.group m (atRow a k) := (group_eq _ _).mpr rfl
    have lt : atRow a h < atRow a k ↔ h<k := latitude_fibre_lt ..
    change (if atRow a h < atRow a k then (if P.group m (atRow a h)=P.group m (atRow a k) then _ else _) else _) = _
    by_cases hk : h<k
    · rw [if_pos (lt.mpr hk),if_pos same,if_pos hk]; rfl
    · rw [if_neg (mt lt.mp hk),if_neg hk]
  · intro b _ ne
    refine sum_eq_zero fun h _ => ?_
    have diff : P.group m (atRow b h) ≠ P.group m (atRow a k) := fun e => ne ((group_eq _ _).mp e)
    change (if _ then (if P.group m (atRow b h)=P.group m (atRow a k) then _ else _) else _) = _
    rw [if_neg diff]; exact ite_self _
  · simp

theorem correction_bulk (P : LatitudePlan) (m : ℕ) (x : P.Row m → ℝ) :
    indexedRunCorrection (P.mult m) x (P.group m) (P.phase m) =
    ∑ i : Fin P.bands, (m*P.count i:ℕ)*runSum (m*P.count i) (fun k => x (atRow (band i) k)) := by
  rw [correction_runs,latitude_sum_split,latitude_sum_split]
  change (∑ j : Fin (m*P.capRows), (P.sites m (north j):ℝ)* @runSum 1 _ _) +
    ((∑ i : Fin P.bands, (m*P.count i:ℕ)*runSum (m*P.count i) _) +
      ∑ j : (Fin (m*P.capRows))ᵒᵈ, (P.sites m (south j):ℝ)* @runSum 1 _ _) = _
  simp only [runSum_one,mul_zero,sum_const_zero,zero_add,add_zero]
  rfl

theorem band_step {P : LatitudePlan} {m : ℕ} (hm : 0<m) {η : ℝ} (e0 : 0≤η) (small : η≤1)
    (acc : P.Accurate latitudeDensity η) (i : Fin P.bands) (k h : Fin (m*P.rows i)) (lt : h<k) :
    let x := fun l : Fin (m*P.rows i) => rowHeight (P.mult m) (P.size m) (atRow (band i) l)
    let d := k.val-h.val
    log (1-Triangular.nome^d) - aspectError η * rowWeight d ≤ rowCorrection (m*P.count i) d (x h) (x k) := by
  let N : ℝ := P.size m
  let n : ℝ := (m*P.count i:ℕ)
  let x := fun l : Fin (m*P.rows i) => rowHeight (P.mult m) N (atRow (band i) l)
  let d := k.val-h.val
  change log (1-Triangular.nome^d)-aspectError η*rowWeight d ≤ rowCorrection _ d (x h) (x k)
  have hN : 0<N := Nat.cast_pos.mpr (P.size_pos hm)
  have total : ∑ t, (P.mult m t:ℝ)=N := by dsimp only [N]; exact_mod_cast P.total_mult m
  have pos (t : P.Row m) := P.sites_pos hm t.1
  have mem (l : Fin (m*P.rows i)) : x l ∈ Set.Ioo 0 1 := rowHeight_mem _ hN total pos _
  have ord : x h<x k := rowHeight_strictMono _ hN pos (show atRow (band i) h < atRow (band i) k by
    exact (latitude_fibre_lt ..).mpr lt)
  have gap : x k-x h=(d:ℝ)*n/N := by
    change (rowLeft _ _ _+n/N/2) - (rowLeft _ _ _+n/N/2) = _
    rw [left_band hm,left_band hm,Nat.cast_sub lt.le]
    change _ = ((k.val:ℝ)-h.val)*n/N
    ring
  obtain ⟨v,hv,mvt⟩ := intermediate_row_aspect (mem h).1 ord (mem k).2 gap
  rw [log_latitudeRadius (mem k).1 (mem k).2,log_latitudeRadius (mem h).1 (mem h).2] at mvt
  let rho := rowDensity N n v
  have inside (l : Fin (m*P.rows i)) : x l ∈ Set.Icc (P.left i.val) (P.left (i.val+1)) := by
    have b := band_interval hm i l
    have w : 0<rowMass (P.mult m) N (atRow (band i) l) := div_pos (Nat.cast_pos.mpr (pos _)) hN
    dsimp only [x,rowHeight]
    exact ⟨by linarith [b.1],by linarith [b.2]⟩
  have den : |rho-latitudeDensity|≤η := by
    change |rowDensity (P.size m) (m*P.count i:ℕ) v-latitudeDensity|≤η
    rw [density_band hm]; exact acc i v ⟨(inside h).1.trans hv.1.le,hv.2.le.trans (inside k).2⟩
  have sq := rowDensity_sq n hN (show v ∈ Set.Ioo 0 1 from ⟨(mem h).1.trans hv.1,hv.2.trans (mem k).2⟩)
  have aspect : n*(logLatitude (x k)-logLatitude (x h))=(d:ℝ)*(rho^2/2) := by
    rw [mvt]; change _ = _*(rowDensity N n v^2/2); rw [sq]
    have v0 := (mem h).1.trans hv.1
    have v1 := sub_pos.mpr (hv.2.trans (mem k).2)
    field_simp [hN.ne',v0.ne',v1.ne'] <;> ring
  have dpos : 1≤d := by dsimp [d]; exact Nat.sub_pos_of_lt lt
  have K3 := latitudeDensity_gt_three
  have rl : latitudeDensity-η≤rho := by linarith [(abs_le.mp den).1]
  have rp : 0≤rho := by linarith
  have close : |rho^2/2-latitudeDensity^2/2| ≤ aspectError η := by
    rw [show rho^2/2-latitudeDensity^2/2=(rho-latitudeDensity)*(rho+latitudeDensity)/2 by ring,
      abs_div,abs_mul,abs_of_nonneg (by linarith : 0≤rho+latitudeDensity),abs_of_pos (by norm_num : (0:ℝ)<2)]
    unfold aspectError
    exact div_le_div_of_nonneg_right (mul_le_mul den (by linarith [(abs_le.mp den).2] : rho+latitudeDensity≤2*latitudeDensity+η)
      (by linarith : 0≤rho+latitudeDensity) e0) (by norm_num)
  have lip := rowTrace_lipschitz dpos (show 1≤rho^2/2 by nlinarith [sq_nonneg (rho-2)])
    (show 1≤latitudeDensity^2/2 by nlinarith [sq_nonneg (latitudeDensity-3)])
  have weight : 0≤rowWeight d := by unfold rowWeight; positivity
  have loss := (abs_le.mp (lip.trans (mul_le_mul_of_nonneg_left close weight))).1
  rw [rowTrace_at_triangular] at loss
  have eq : rowCorrection (m*P.count i) d (x h) (x k) = rowTrace d (rho^2/2) := by
    unfold rowCorrection rowTrace
    change log (1-(-1:ℝ)^d*exp (-n*(logLatitude (x k)-logLatitude (x h)))) = _
    have ex : -n*(logLatitude (x k)-logLatitude (x h)) = -(d:ℝ)*(rho^2/2) := by linarith only [aspect]
    rw [ex]
  rw [eq]; linarith only [loss]

end LatitudePlan
end SphericalLogEnergy.Latitude
