/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussPhaseChecks
import GaussError
import GaussPi

noncomputable section
namespace SphericalLogEnergy.Gauss
open Real Complex

private theorem rounded_error (p : ℕ → ℤ) (r : PhaseRow) {v : ℤ}
    (h : roundedTaylor p r.angle v) :
    |(v:ℚ)/phaseScale-trigCoefficient p (inputAngle r)| ≤ 1/(phaseScale:ℚ) := by
  have hs : (0:ℚ) < phaseScale := by exact_mod_cast phaseScale_pos
  have ht : (0:ℚ) < taylorDen := by norm_num [taylorDen,phaseScale]
  have hh : |(v:ℚ)*taylorDen-(phaseScale:ℚ)*(taylorNum p r.angle:ℚ)| ≤ taylorDen := by
    unfold roundedTaylor at h
    exact_mod_cast h
  have he : ((v:ℚ)/phaseScale-trigCoefficient p (inputAngle r))*
      ((phaseScale:ℚ)*taylorDen) = v*taylorDen-(phaseScale:ℚ)*(taylorNum p r.angle:ℚ) := by
    rw [← taylor_scaled p r]
    field_simp
    <;> ring
  apply (mul_le_mul_iff_left₀ (mul_pos hs ht)).mp
  calc
    _ = |((v:ℚ)/phaseScale-trigCoefficient p (inputAngle r))*((phaseScale:ℚ)*taylorDen)| := by
      rw [abs_mul,abs_of_pos (mul_pos hs ht)]
    _ ≤ taylorDen := he ▸ hh
    _ = _ := by field_simp

private theorem node_approximation (i : Fin 96) :
    |node i-(approxNode i:ℝ)| ≤ 2/(denominator:ℝ) := by
  obtain ⟨⟨hl,hh⟩,_⟩ := root_spec i
  unfold shiftedLo at hl
  unfold shiftedHi at hh
  unfold node approxNode
  push_cast
  have hs : (0:ℝ) < denominator := by norm_num [denominator]
  rw [abs_le]
  constructor <;> field_simp at hl hh ⊢ <;> nlinarith

private theorem node_angle_error (i : Fin 96)
    (hπ : |π-(piMid:ℝ)| ≤ 1/10^40) :
    |π*node i/64-(inputAngle phaseRows[i.val]!:ℝ)| ≤ 2/(phaseScale:ℝ) := by
  obtain ⟨_,hr,_,_⟩ := of_decide_eq_true (all_phase_inputs i)
  have hr' := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at hr'
  have hn : |node i| ≤ 1 := abs_le.mpr (node_in_unit_interval i)
  have hm : |(piMid:ℝ)| ≤ 4 := by norm_num [piMid]
  have hb := mul_le_mul hπ hn (abs_nonneg _) (by positivity)
  have hc := mul_le_mul hm (node_approximation i) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hb hc
  have ht := abs_add_le ((π-(piMid:ℝ))*node i) ((piMid:ℝ)*(node i-(approxNode i:ℝ)))
  rw [show (π-(piMid:ℝ))*node i+(piMid:ℝ)*(node i-(approxNode i:ℝ)) =
    π*node i-(piMid:ℝ)*(approxNode i:ℝ) by ring] at ht
  have ha : |π*node i/64-(piMid:ℝ)*(approxNode i:ℝ)/64| ≤ 1/(phaseScale:ℝ) := by
    rw [← sub_div, abs_div]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<64)]
    have h := ht.trans (add_le_add hb hc)
    have hD : denominator = 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816 := by decide +kernel
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans (by norm_num [phaseScale,hD])
  rw [abs_sub_comm] at hr'
  exact ((abs_sub_le (π*node i/64) ((piMid:ℝ)*(approxNode i:ℝ)/64)
    (inputAngle phaseRows[i.val]!:ℝ)).trans (add_le_add ha hr')).trans_eq (by ring)

private theorem center_approximation (i : Fin 96) :
    ‖smallPhase (inputAngle phaseRows[i.val]!)-phaseRows[i.val]!.center.value‖ ≤ 2/(phaseScale:ℝ) := by
  let r := phaseRows[i.val]!
  obtain ⟨_,_,hx,hy⟩ := of_decide_eq_true (all_phase_inputs i)
  have hx' := (Rat.cast_le (K := ℝ)).mpr (rounded_error iRe r hx)
  have hy' := (Rat.cast_le (K := ℝ)).mpr (rounded_error iIm r hy)
  push_cast at hx' hy'
  rw [abs_sub_comm] at hx' hy'
  apply (norm_le_abs_re_add_abs_im _).trans
  change |(smallPhase (inputAngle r)-r.center.value).re|+
    |(smallPhase (inputAngle r)-r.center.value).im| ≤ _
  simp only [smallPhase,GridComplex.value,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ratCast_re,Complex.ratCast_im,
    I_re,I_im,mul_zero,mul_one,add_zero,zero_add,sub_self]
  exact (add_le_add hx' hy').trans_eq (by ring)

theorem small_node_phase (i : Fin 96) (hπ : |π-(piMid:ℝ)| ≤ 1/10^40) :
    ‖Complex.exp (((π*node i/64:ℝ):ℂ)*I)-phaseRows[i.val]!.center.value‖ ≤ 8/(phaseScale:ℝ) := by
  let r := phaseRows[i.val]!
  let q := inputAngle r
  have hq : |(q:ℝ)| ≤ 1/16 := by
    have h : |q| ≤ 1/16 := (of_decide_eq_true (all_phase_inputs i)).1
    have hh := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hh
    exact hh
  have ha := phase_lipschitz (π*node i/64) (q:ℝ)
  have hb := smallPhase_error q hq
  have hc := center_approximation i
  have h₁ := dist_triangle (Complex.exp (((π*node i/64:ℝ):ℂ)*I)) (Complex.exp ((q:ℂ)*I)) (smallPhase q)
  have h₂ := dist_triangle (Complex.exp (((π*node i/64:ℝ):ℂ)*I)) (smallPhase q) r.center.value
  simp only [dist_eq_norm] at h₁ h₂
  have hε : (1/2^126:ℝ) ≤ 1/(phaseScale:ℝ) := by norm_num [phaseScale]
  rw [Complex.ofReal_ratCast] at ha
  have hd : |π*node i/64-(q:ℝ)| ≤ 2/(phaseScale:ℝ) := node_angle_error i hπ
  have h := h₂.trans (add_le_add (h₁.trans (add_le_add (ha.trans (mul_le_mul_of_nonneg_left hd
    (by norm_num))) (hb.trans hε))) hc)
  exact h.trans (by norm_num [phaseScale])

theorem harmonic_mem (i : Fin 96) (k : Fin 12) :
    let b := phaseRows[i.val]!.bounds[k.val]!
    let t := ((k.val+1:ℕ):ℝ)*(π*node i)
    (b.reLo:ℝ) ≤ Real.cos t ∧ Real.cos t ≤ b.reHi ∧
    (b.imLo:ℝ) ≤ Real.sin t ∧ Real.sin t ≤ b.imHi := by
  let r := phaseRows[i.val]!
  let j := k.val+1
  let t := (j:ℝ)*(π*node i)
  let v := (r.center.squareSteps 6).powers j
  let b := r.bounds[k.val]!
  have hs : (0:ℝ) < phaseScale := by exact_mod_cast phaseScale_pos
  have hπ : |π-(piMid:ℝ)| ≤ 1/10^40 := by
    rw [abs_le]
    norm_num [piMid] at *
    constructor <;> linarith only [pi_lower_40,pi_upper_40]
  have h := r.center.harmonic_accuracy (π*node i) (small_node_phase i hπ) j
  change ‖Complex.exp ((t:ℂ)*I)-v.value‖ ≤ (powerError j:ℝ)/phaseScale at h
  have hx := abs_le.mp ((abs_re_le_norm _).trans h)
  have hy := abs_le.mp ((abs_im_le_norm _).trans h)
  simp only [Complex.sub_re,Complex.sub_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,
    GridComplex.value] at hx hy
  obtain ⟨h₁,h₂,h₃,h₄⟩ := of_decide_eq_true (all_phase_outputs i k)
  have a : (b.reLo:ℝ)*phaseScale ≤ (v.x:ℝ)-(powerError j:ℝ) := by exact_mod_cast h₁
  have c : (v.x:ℝ)+(powerError j:ℝ) ≤ (b.reHi:ℝ)*phaseScale := by exact_mod_cast h₂
  have d : (b.imLo:ℝ)*phaseScale ≤ (v.y:ℝ)-(powerError j:ℝ) := by exact_mod_cast h₃
  have e : (v.y:ℝ)+(powerError j:ℝ) ≤ (b.imHi:ℝ)*phaseScale := by exact_mod_cast h₄
  change (b.reLo:ℝ) ≤ Real.cos t ∧ Real.cos t ≤ b.reHi ∧
    (b.imLo:ℝ) ≤ Real.sin t ∧ Real.sin t ≤ b.imHi
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  field_simp at hx₁ hx₂ hy₁ hy₂
  constructor
  · apply (mul_le_mul_iff_left₀ hs).mp
    linarith
  constructor
  · apply (mul_le_mul_iff_left₀ hs).mp
    linarith
  constructor <;> apply (mul_le_mul_iff_left₀ hs).mp <;> linarith

end SphericalLogEnergy.Gauss
