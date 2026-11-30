/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VertexDerivative

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Triangular Finset Set MeasureTheory

private def slope (r : ℝ) := ∑' k,vertexTermDerivative k r
private def finiteSlope (r : ℝ) := ∑ k ∈ range 12,vertexTermDerivative k r

private theorem clip_pos : 0 < clipRadius := by unfold clipRadius radiusSq; positivity

private theorem slope_bound {r : ℝ} (hr : |r| ≤ clipRadius) : |slope r| ≤ 2 := by
  have hb := fun k => vertex_term_derivative_bound k hr
  have hs := Summable.of_norm_bounded vertex_majorant_summable hb
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/27)
    (by norm_num : (1/27:ℝ) < 1)).mul_left ((26/clipRadius)*(1/27:ℝ))
  have h : HasSum (fun n : ℕ => (26/clipRadius)*(1/27:ℝ)^(n+1)) (1/clipRadius) := by
    have he (n : ℕ) : (26/clipRadius)*(1/27:ℝ)^(n+1) =
        ((26/clipRadius)*(1/27:ℝ))*(1/27)^n := by rw [pow_succ]; ring
    simp_rw [he]
    have hv : (26/clipRadius)*(1/27:ℝ)*(1-1/27)⁻¹ = 1/clipRadius := by ring
    exact hv ▸ hg
  apply (hs.hasSum.norm_le_of_bounded h hb).trans
  apply (div_le_iff₀ clip_pos).mpr
  linarith [radius_enclosure.1]

private theorem slope_cont : ContinuousOn slope (Icc 0 clipRadius) := by
  apply continuousOn_tsum (fun k => (show Continuous (vertexTermDerivative k) by
    unfold vertexTermDerivative; fun_prop).continuousOn) vertex_majorant_summable
  intro n x hx
  exact vertex_term_derivative_bound n (by simpa [abs_of_nonneg hx.1] using hx.2)

private theorem finiteSlope_cont : Continuous finiteSlope := by
  unfold finiteSlope vertexTermDerivative
  fun_prop

def finiteCircularLoss := ∫ r in (0:ℝ)..clipRadius,(finiteSlope r)^2*r

theorem circularLoss_error : |circularLoss-finiteCircularLoss| ≤ 2/10^17 := by
  have he : circularLoss = ∫ r in (0:ℝ)..clipRadius,(slope r)^2*r := by
    apply intervalIntegral.integral_congr_Ioo_of_le clip_pos.le
    intro x hx
    dsimp only
    rw [vertexTrace_derivative hx.1 hx.2]
    rfl
  have hs : IntervalIntegrable (fun r => (slope r)^2*r) volume 0 clipRadius :=
    ((slope_cont.pow 2).mul continuousOn_id).intervalIntegrable_of_Icc clip_pos.le
  have hf : Continuous (fun r => (finiteSlope r)^2*r) := (finiteSlope_cont.pow 2).mul continuous_id
  rw [he,finiteCircularLoss,← intervalIntegral.integral_sub hs (hf.intervalIntegrable ..)]
  have hb (x : ℝ) (hx : x ∈ uIoc 0 clipRadius) :
      ‖(slope x)^2*x-(finiteSlope x)^2*x‖ ≤ (4.1*(1.08/10^17))*clipRadius := by
    rw [uIoc_of_le clip_pos.le] at hx
    have hxr : |x| ≤ clipRadius := by simpa [abs_of_pos hx.1] using hx.2
    have herror : |slope x-finiteSlope x| ≤ 1.08/10^17 := vertex_derivative_tail hxr
    have hb := slope_bound hxr
    have hf : |finiteSlope x| ≤ 2.1 := by
      have hh := abs_sub_le (finiteSlope x) (slope x) 0
      rw [sub_zero,sub_zero,abs_sub_comm (finiteSlope x)] at hh
      linarith
    have ha : |slope x+finiteSlope x| ≤ 4.1 := (abs_add_le ..).trans ((add_le_add hb hf).trans (by norm_num))
    rw [Real.norm_eq_abs,show (slope x)^2*x-(finiteSlope x)^2*x =
      (slope x+finiteSlope x)*(slope x-finiteSlope x)*x by ring,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul ha herror (abs_nonneg _) (by norm_num)) hxr (abs_nonneg _) (by norm_num)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
  rw [sub_zero,abs_of_pos clip_pos,mul_assoc,← sq,clipRadius_sq]
  nlinarith only [radiusSq_bounds.2]

private theorem integrate_power_pair (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (a b R : ℝ) :
    (∫ x in (0:ℝ)..R,(a*x^(p-1))*(b*x^(q-1))*x) =
      a*b*R^(p+q)/((p:ℝ)+q) := by
  have h (x : ℝ) : (a*x^(p-1))*(b*x^(q-1))*x = (a*b)*x^(p+q-1) := by
    rw [show p+q-1=(p-1)+(q-1)+1 by omega,pow_add,pow_add,pow_one]; ring
  rw [intervalIntegral.integral_congr (fun x _ => h x),intervalIntegral.integral_const_mul,integral_pow,
    show p+q-1+1=p+q by omega,zero_pow (by omega : p+q ≠ 0),sub_zero]
  rw [← Nat.cast_succ,show (p+q-1).succ=p+q by omega,Nat.cast_add]
  ring

def weightedVertexMode (k : ℕ) :=
  ((6*(k+1):ℕ):ℝ)*latticeHarmonic (6*(k+1))*(-1:ℝ)^(k+1)*clipRadius^(6*(k+1))

theorem finiteCircularLoss_eq : finiteCircularLoss = ∑ i ∈ range 12,∑ j ∈ range 12,
    weightedVertexMode i*weightedVertexMode j/((6*(i+1):ℕ)+(6*(j+1):ℕ):ℝ) := by
  let n (i : ℕ) := 6*(i+1)
  let a (i : ℕ) := (n i:ℝ)*latticeHarmonic (n i)*(-1:ℝ)^(i+1)
  let F (i j : ℕ) (x : ℝ) := (a i*x^(n i-1))*(a j*x^(n j-1))*x
  have hf (i j) : Continuous (F i j) := by dsimp [F]; fun_prop
  have h (x : ℝ) : (finiteSlope x)^2*x = ∑ i ∈ range 12,∑ j ∈ range 12,F i j x := by
    simp only [finiteSlope,sq,sum_mul,mul_sum,F]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    dsimp [vertexTermDerivative,a,n]; ring
  rw [finiteCircularLoss,intervalIntegral.integral_congr (fun x _ => h x),intervalIntegral.integral_finsetSum
    (fun i _ => (continuous_finsetSum _ (fun j _ => hf i j)).intervalIntegrable ..)]
  apply sum_congr rfl; intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hf i j).intervalIntegrable ..)]
  apply sum_congr rfl; intro j _
  dsimp only [F]
  rw [integrate_power_pair _ _ (by dsimp [n]; omega) (by dsimp [n]; omega),pow_add]
  dsimp [weightedVertexMode,a,n]
  push_cast
  ring

end SphericalLogEnergy.Sector
