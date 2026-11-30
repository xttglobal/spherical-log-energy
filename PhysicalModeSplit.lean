/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalHarmonicDifferential
import InteriorModeProfiles
import ComplexModes

noncomputable section
namespace SphericalLogEnergy.Sector
open Real Finset Set

private theorem ofReal_scaled_series {g : ℕ → ℝ} {f : ℕ → ℂ} {c : ℝ}
    (h : ∀ n,f n=((c*g n:ℝ):ℂ)) (hf : Summable f) :
    ((c*(∑' n,g n):ℝ):ℂ)=(∑ k : Fin 12,f k.val)+∑' j : ℕ,f (j+12) := by
  rw [←tsum_mul_left,Complex.ofReal_tsum]
  simp_rw [←h]
  rw [Fin.sum_univ_eq_sum_range,hf.sum_add_tsum_nat_add]

theorem full_mode_at_node (L A : ℂ) (u : ℝ) (k : Fin 12) :
    fullRadialCoefficient L A u k.val=modeDC (L^2) A u k ∧
    fullAngularCoefficient L A u k.val=modeEC (L^2) A u k := by
  have hp : fullRadialPower L k.val=nodeRadialC (L^2) k := by
    unfold fullRadialPower nodeRadialC harmonicOrder fullOrder
    rw [←pow_mul,←Nat.mul_assoc]
  have hz : nodePhaseC (u:ℂ) k=(((k.val+1:ℕ):ℝ)*π*u:ℝ) := by
    unfold nodePhaseC; push_cast; rfl
  simp only [modeDC,modeEC,fullRadialCoefficient,fullAngularCoefficient,hp,hz,←Complex.ofReal_cos,
    ←Complex.ofReal_sin,angularSignC,fullOrder,harmonicOrder,and_self]

theorem harmonic_value_split {L w : ℝ} (u : ℝ) (hL : ‖(L:ℂ)‖≤0.631)
    (hA : ‖((6*w/π:ℝ):ℂ)‖≤2.2) :
    (harmonics L u w:ℂ)=(∑ k,modeDC ((L:ℂ)^2) (6*w/π:ℝ) u k)+tailValue L (6*w/π:ℝ) u := by
  let A := ((6*w/π:ℝ):ℂ)
  let f := fullRadialCoefficient (L:ℂ) A u
  have hs : Summable f := (summable_nat_add_iff (f:=f) 12).mp
    (Summable.of_norm_bounded ((unweighted_modes_tail hL).1.mul_left 11)
      (fun k => (fullMode_majorants hL hA u (k+12)).1))
  have h (n : ℕ) : f n=((1*harmonicTerm L u w n:ℝ):ℂ) := by
    dsimp only [f,A,fullRadialCoefficient,fullRadialPower,fullOrder,harmonicTerm]
    push_cast; ring
  have H := ofReal_scaled_series h hs
  rw [one_mul] at H
  simp only [f,fun k : Fin 12 => (full_mode_at_node (L:ℂ) A u k).1] at H
  exact H

private theorem radius_power (L x : ℝ) (k : ℕ) :
    L*(L*x)^(fullOrder k-1)=L^(fullOrder k)*x^(fullOrder k-1) := by
  have h : 1≤fullOrder k := by unfold fullOrder; omega
  rw [mul_pow,←mul_assoc,←pow_succ',Nat.sub_add_cancel h]

private theorem divide_power (x : ℝ) (hx : x≠0) (k : ℕ) :
    x^(fullOrder k)/x=x^(fullOrder k-1) := by
  have hn : 1≤fullOrder k := by unfold fullOrder; omega
  apply (div_eq_iff hx).mpr
  rw [←pow_succ,Nat.sub_add_cancel hn]

theorem harmonic_partials_split {L w x : ℝ} (m u : ℝ) (hw : w≠0) (hx : x≠0)
    (hA : |6*w/π|≤2.2) (hr : |L*x|≤0.631) :
    let A := ((6*w/π:ℝ):ℂ)
    let p := (L*x,m+w*u)
    ((L*(∑' k,rayTermR m w k p):ℝ):ℂ) =
      (∑ k,(harmonicOrder k:ℂ)*modeDC ((L:ℂ)^2) A u k*(x:ℂ)^(harmonicOrder k-1))+tailRadial L A u x ∧
    (((∑' k,rayTermA m w k p)/x:ℝ):ℂ) =
      (∑ k,modeEC ((L:ℂ)^2) A u k*(x:ℂ)^(harmonicOrder k-1))+tailAngular L A u x := by
  let A := ((6*w/π:ℝ):ℂ)
  let p := (L*x,m+w*u)
  let R (n : ℕ) := (fullOrder n:ℂ)*fullRadialCoefficient L A u n*(x:ℂ)^(fullOrder n-1)
  let E (n : ℕ) := fullAngularCoefficient L A u n*(x:ℂ)^(fullOrder n-1)
  have hu : (m+w*u-m)/w=u := by field_simp; ring
  have hR (n : ℕ) : R n=((L*rayTermR m w n p:ℝ):ℂ) := by
    dsimp only [R,fullRadialCoefficient,fullRadialPower,rayTermR,rayPhase,p,Prod.fst,Prod.snd]
    rw [hu]
    have H := congrArg Complex.ofReal (radius_power L x n)
    simp only [Complex.ofReal_mul,Complex.ofReal_pow] at H
    dsimp only [A]; push_cast
    linear_combination -((fullOrder n:ℂ)*latticeHarmonic (fullOrder n)*
      ((-1:ℂ)^(n+1)+(6*(w:ℂ)/π)^2*(Complex.cos (((n:ℂ)+1)*π*u)-(-1:ℂ)^(n+1))))*H
  have hE (n : ℕ) : E n=((x⁻¹*rayTermA m w n p:ℝ):ℂ) := by
    dsimp only [E,fullAngularCoefficient,fullRadialPower,rayTermA,p,Prod.fst,Prod.snd]
    rw [hu,mul_pow]
    have H : x⁻¹*x^(fullOrder n)=x^(fullOrder n-1) := by simpa only [div_eq_mul_inv,mul_comm] using divide_power x hx n
    dsimp only [A]; push_cast
    have H' := congrArg Complex.ofReal H
    simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow] at H'
    linear_combination ((6*(w:ℂ)/π)*(fullOrder n:ℂ)*latticeHarmonic (fullOrder n)*(L:ℂ)^(fullOrder n)*
      Complex.sin (((n:ℂ)+1)*π*u))*H'
  obtain ⟨hr',ha'⟩ := rayPartials_summable (p:=p) m hA hr
  have hsR : Summable R := (Complex.ofRealCLM.summable (hr'.mul_left L)).congr (fun n => (hR n).symm)
  have hsE : Summable E := (Complex.ofRealCLM.summable (ha'.mul_left x⁻¹)).congr (fun n => (hE n).symm)
  have Hr := ofReal_scaled_series hR hsR
  have He := ofReal_scaled_series hE hsE
  simp only [R,fun k : Fin 12 => (full_mode_at_node (L:ℂ) A u k).1] at Hr
  simp only [E,fun k : Fin 12 => (full_mode_at_node (L:ℂ) A u k).2] at He
  refine ⟨Hr,?_⟩
  rw [div_eq_inv_mul (∑' k,rayTermA m w k p) x]
  exact He

end SphericalLogEnergy.Sector
