/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InteriorHarmonicTail
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Set Finset ContinuousLinearMap

def rayPhase (u w : ℝ) (k : ℕ) :=
  (-1:ℝ)^(k+1)+(6*w/π)^2*(cos ((k+1:ℕ)*π*u)-(-1:ℝ)^(k+1))

def rayTermR (m w : ℝ) (k : ℕ) (p : ℝ×ℝ) :=
  (fullOrder k:ℝ)*latticeHarmonic (fullOrder k)*p.1^(fullOrder k-1)*rayPhase ((p.2-m)/w) w k

def rayTermA (m w : ℝ) (k : ℕ) (p : ℝ×ℝ) :=
  -(6*w/π)*(fullOrder k:ℝ)*latticeHarmonic (fullOrder k)*p.1^(fullOrder k)*
    sin ((k+1:ℕ)*π*((p.2-m)/w))

def rayTermDifferential (m w : ℝ) (k : ℕ) (p : ℝ×ℝ) : (ℝ×ℝ) →L[ℝ] ℝ :=
  rayTermR m w k p • fst ℝ ℝ ℝ + rayTermA m w k p • snd ℝ ℝ ℝ

private theorem rayTerm_hasFDerivAt (m : ℝ) {w : ℝ} (hw : w≠0) (k : ℕ) (p : ℝ×ℝ) :
    HasFDerivAt (fun q : ℝ×ℝ => harmonicTerm q.1 ((q.2-m)/w) w k) (rayTermDifferential m w k p) p := by
  let n := fullOrder k
  let A := 6*w/π
  let sign := (-1:ℝ)^(k+1)
  let c := ((k+1:ℕ):ℝ)*π
  have hr : HasFDerivAt (fun q : ℝ×ℝ => q.1^n) _ p := (hasFDerivAt_fst (𝕜:=ℝ)).pow n
  have hθ := ((hasFDerivAt_snd (𝕜:=ℝ) (p:=p)).sub_const m).const_smul w⁻¹
  have hphase := (((hθ.const_mul c).cos.sub_const sign).const_mul (A^2)).const_add sign
  have h := (hr.const_mul (latticeHarmonic n)).mul hphase
  have harg (t : ℝ) : w⁻¹*(t-m)=(t-m)/w := by ring
  apply (h.congr_of_eventuallyEq (f₁:=fun q : ℝ×ℝ => harmonicTerm q.1 ((q.2-m)/w) w k)
    (Filter.Eventually.of_forall (fun q => by
      simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,harg]
      rfl))).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [rayTermDifferential,rayTermR,rayTermA,rayPhase,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    Pi.smul_apply,smul_eq_mul,nsmul_eq_mul,harg,fullOrder,n,A,c,sign,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp [hw,pi_ne_zero]
  <;> ring

private theorem phase_abs {w : ℝ} (hA : |6*w/π| ≤ 2.2) (u : ℝ) (k : ℕ) : |rayPhase u w k| ≤ 11 := by
  have hs : |(-1:ℝ)^(k+1)|=1 := by simp
  have hc := abs_sub (cos ((k+1:ℕ)*π*u)) ((-1:ℝ)^(k+1))
  rw [hs] at hc
  have hd : |cos ((k+1:ℕ)*π*u)-(-1:ℝ)^(k+1)|≤2 := by linarith [abs_cos_le_one ((k+1:ℕ)*π*u)]
  have ha := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hA
  apply (abs_add_le ..).trans
  rw [hs,abs_mul,abs_pow]
  linarith only [mul_le_mul ha hd (abs_nonneg _) (by norm_num)]

private theorem termDifferential_majorant (m : ℝ) {w : ℝ} (hA : |6*w/π| ≤ 2.2)
    (k : ℕ) {p : ℝ×ℝ} (hr : |p.1| ≤ 0.631) :
    ‖rayTermDifferential m w k p‖ ≤ 520*(0.0411:ℝ)^(k+1) := by
  let n := fullOrder k
  have hn : 1≤n := by dsimp [n,fullOrder]; omega
  let c := (n:ℝ)*|latticeHarmonic n|
  have h0 : c*0.631^n ≤ 26*(0.0411:ℝ)^(k+1) := by
    have h := fullPower_majorant (L:=(0.631:ℂ)) (by norm_num) k
    simp only [fullRadialPower,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs] at h
    norm_num at h
    dsimp only [c,n]; rw [mul_assoc]; convert h using 1 <;> norm_num [mul_assoc]
  have hc : 0≤c := by dsimp [c]; positivity
  have ht : c*|p.1|^(n-1) ≤ (26*(0.0411:ℝ)^(k+1))/0.631 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    calc
      _ ≤ c*0.631^(n-1)*0.631 := by gcongr
      _ = c*0.631^n := by rw [mul_assoc,←pow_succ,Nat.sub_add_cancel hn]
      _ ≤ _ := h0
  have hq := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr n) hc).trans h0
  have hR : |rayTermR m w k p| ≤ ((26*(0.0411:ℝ)^(k+1))/0.631)*11 := by
    unfold rayTermR
    simp only [abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (fullOrder k) : (0:ℝ)≤_)]
    exact mul_le_mul ht (phase_abs hA _ _) (abs_nonneg _) (by positivity)
  have hE : |rayTermA m w k p| ≤ 2.2*(26*(0.0411:ℝ)^(k+1)) := by
    unfold rayTermA
    simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg (Nat.cast_nonneg (fullOrder k) : (0:ℝ)≤_)]
    have h := mul_le_mul hA hq (by positivity) (by norm_num)
    dsimp only [c,n] at h
    calc
      _ ≤ (|6*w/π| *(fullOrder k:ℝ)*|latticeHarmonic (fullOrder k)| *|p.1|^fullOrder k)*1 := by
        gcongr; exact abs_sin_le_one _
      _ ≤ _ := by simpa only [mul_one,mul_assoc] using h
  apply (norm_add_le ..).trans
  simp only [norm_smul,ContinuousLinearMap.norm_fst,ContinuousLinearMap.norm_snd,mul_one,Real.norm_eq_abs]
  apply (add_le_add hR hE).trans
  calc
    _ = (26/0.631*11+2.2*26)*(0.0411:ℝ)^(k+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem harmonics_frechet (m : ℝ) {w : ℝ} (hw : w≠0) (hA : |6*w/π|≤2.2) {p : ℝ×ℝ}
    (hr : |p.1|<0.631) : HasFDerivAt (fun q : ℝ×ℝ => harmonics q.1 ((q.2-m)/w) w)
    (∑' k, rayTermDifferential m w k p) p := by
  let B : Set (ℝ×ℝ) := Ioo (-0.631:ℝ) 0.631 ×ˢ univ
  have hp : p∈B := ⟨abs_lt.mp hr,mem_univ _⟩
  have hg := (summable_nat_add_iff (f:=fun n : ℕ => (0.0411:ℝ)^n) 1).mpr
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) |>.mul_left 520
  apply hasFDerivAt_tsum_of_isPreconnected (s:=B) (x₀:=((0,0):ℝ×ℝ)) hg
    (isOpen_Ioo.prod isOpen_univ) ((convex_Ioo _ _).prod convex_univ).isPreconnected
    (fun k q _ => rayTerm_hasFDerivAt m hw k q) (fun k q hq => termDifferential_majorant m hA k (abs_lt.mpr hq.1).le)
    (by exact ⟨by norm_num,mem_univ _⟩) _ hp
  have hzero (k : ℕ) : harmonicTerm 0 ((0-m)/w) w k=0 := by
    simp [harmonicTerm,zero_pow (by omega : 6*(k+1)≠0)]
  simpa only [hzero] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))

theorem rayDifferential_summable (m : ℝ) {w : ℝ} (hA : |6*w/π|≤2.2) {p : ℝ×ℝ} (hr : |p.1|≤0.631) :
    Summable (fun k => rayTermDifferential m w k p) := by
  have hg := (summable_nat_add_iff (f:=fun n : ℕ => (0.0411:ℝ)^n) 1).mpr
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) |>.mul_left 520
  exact Summable.of_norm_bounded hg (fun k => termDifferential_majorant m hA k hr)

theorem rayPartials_summable (m : ℝ) {w : ℝ} (hA : |6*w/π|≤2.2) {p : ℝ×ℝ} (hr : |p.1|≤0.631) :
    Summable (fun k => rayTermR m w k p) ∧ Summable (fun k => rayTermA m w k p) := by
  have h := rayDifferential_summable m hA hr
  constructor
  · simpa [rayTermDifferential] using (ContinuousLinearMap.apply ℝ ℝ ((1,0):ℝ×ℝ)).summable h
  · simpa [rayTermDifferential] using (ContinuousLinearMap.apply ℝ ℝ ((0,1):ℝ×ℝ)).summable h

theorem harmonic_curve_differential (m : ℝ) {w : ℝ} (hw : w≠0) (hA : |6*w/π|≤2.2)
    {r θ : ℝ → ℝ} {v dr da : ℝ} (hr : HasDerivAt r dr v) (ht : HasDerivAt θ da v)
    (hR : |r v|<0.631) :
    HasDerivAt (fun t => harmonics (r t) ((θ t-m)/w) w)
      ((∑' k,rayTermR m w k (r v,θ v))*dr+(∑' k,rayTermA m w k (r v,θ v))*da) v := by
  let p := (r v,θ v)
  have h := (harmonics_frechet (p:=p) m hw hA hR).comp_hasDerivAt v (hr.prodMk ht)
  apply h.congr_deriv
  let ev := ContinuousLinearMap.apply ℝ ℝ (dr,da)
  have he := ev.map_tsum (rayDifferential_summable (p:=p) m hA hR.le)
  obtain ⟨h1,h2⟩ := rayPartials_summable (p:=p) m hA hR.le
  change ev (∑' k,rayTermDifferential m w k p)=_
  rw [he]
  change (∑' k,(rayTermR m w k p*dr+rayTermA m w k p*da))=_
  rw [(h1.mul_right dr).tsum_add (h2.mul_right da),tsum_mul_right,tsum_mul_right]

end SphericalLogEnergy.Sector
