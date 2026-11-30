/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedCellRays
import LatticeSector

noncomputable section
open Set Real
open scoped InnerProductSpace
namespace SphericalLogEnergy

def facetPoints (S : Set ℂ) (R : ℝ) (a : ℂ) := clippedPlanarCell S R ∩ {z | 2*⟪z,a⟫_ℝ = ‖a‖^2}
def facetParameter (a z : ℂ) := (z/a).im
def facetPoint (a : ℂ) (t : ℝ) := (⟨1/2,t⟩ : ℂ)*a
def facetParameters (S : Set ℂ) (R : ℝ) (a : ℂ) := facetParameter a '' facetPoints S R a

theorem facetPoint_bisector (a : ℂ) (t : ℝ) : 2*⟪facetPoint a t,a⟫_ℝ = ‖a‖^2 := by
  change 2 * (a * (starRingEnd ℂ) (facetPoint a t)).re = ‖a‖^2
  simp [facetPoint,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem facetPoint_parameter {a z : ℂ} (ha : a ≠ 0) (hz : 2*⟪z,a⟫_ℝ = ‖a‖^2) :
    facetPoint a (facetParameter a z) = z := by
  have h : (z/a).re = 1/2 := by
    change 2*(a*(starRingEnd ℂ) z).re = ‖a‖^2 at hz
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sq_norm] at hz
    rw [Complex.div_re,←add_div,div_eq_div_iff (mt Complex.normSq_eq_zero.mp ha) (by norm_num : (2:ℝ) ≠ 0)]
    linarith
  rw [facetPoint,show (⟨1/2,facetParameter a z⟩ : ℂ) = z/a by exact Complex.ext h.symm rfl,div_mul_cancel₀ z ha]

theorem facetParameter_facetPoint {a : ℂ} (ha : a ≠ 0) (t : ℝ) :
    facetParameter a (facetPoint a t) = t := by simp [facetParameter,facetPoint,ha]

theorem facetParameters_compact (S : Set ℂ) (R : ℝ) (a : ℂ) : IsCompact (facetParameters S R a) := by
  apply IsCompact.image _ (by unfold facetParameter; fun_prop)
  apply (clippedPlanarCell_compact S R).inter_right
  apply isClosed_eq _ continuous_const
  fun_prop

theorem facetParameters_interval (S : Set ℂ) (R : ℝ) {a : ℂ} (ha : a ≠ 0) (h : (facetParameters S R a).Nonempty) :
    facetParameters S R a = Icc (sInf (facetParameters S R a)) (sSup (facetParameters S R a)) := by
  let T := facetParameters S R a
  have hc := facetParameters_compact S R a
  have hc' : Convex ℝ T := by
    rintro t ⟨z,⟨hz,hza⟩,rfl⟩ v ⟨w,⟨hw,hwa⟩,rfl⟩ c d hcp hdp hcd
    refine ⟨c • z + d • w,⟨clippedPlanarCell_convex S R hz hw hcp hdp hcd,?_⟩,?_⟩
    · change 2*⟪c • z + d • w,a⟫_ℝ = ‖a‖^2
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
      change 2*⟪z,a⟫_ℝ = ‖a‖^2 at hza
      change 2*⟪w,a⟫_ℝ = ‖a‖^2 at hwa
      linear_combination c*hza+d*hwa + ‖a‖^2*hcd
    · simp [facetParameter,Complex.real_smul,add_div,mul_div_assoc,Complex.mul_im]
  apply Set.Subset.antisymm
  · exact fun t ht => ⟨csInf_le hc.bddBelow ht,le_csSup hc.bddAbove ht⟩
  · exact hc'.ordConnected.out (hc.sInf_mem h) (hc.sSup_mem h)

theorem facetPoint_norm (a : ℂ) (t : ℝ) :
    ‖facetPoint a t‖ = Sector.sectorLength (‖a‖/2) (arctan (2*t)) := by
  rw [facetPoint,norm_mul,Sector.sectorLength,Real.cos_arctan]
  have he : ‖(⟨1/2,t⟩ : ℂ)‖ = sqrt (1+(2*t)^2)/2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm,Complex.normSq_apply,div_pow,sq_sqrt (by positivity)]
    norm_num
    <;> ring
  rw [he,one_div,div_inv_eq_mul]
  ring

def facetAngle (a z : ℂ) := arctan (2*facetParameter a z)
def facetLower (S : Set ℂ) (R : ℝ) (a : ℂ) := arctan (2*sInf (facetParameters S R a))
def facetUpper (S : Set ℂ) (R : ℝ) (a : ℂ) := arctan (2*sSup (facetParameters S R a))
def facetMid (S : Set ℂ) (R : ℝ) (a : ℂ) := (facetLower S R a+facetUpper S R a)/2
def facetWidth (S : Set ℂ) (R : ℝ) (a : ℂ) := (facetUpper S R a-facetLower S R a)/2

/-- The first contact point on the physical bisector belongs to its actual
angular sector and has the manuscript radius d/cos θ. -/
theorem facet_geometry {S : Set ℂ} {R : ℝ} {a z : ℂ} (ha : a ≠ 0) (hz : z ∈ facetPoints S R a) :
    facetAngle a z ∈ Icc (facetMid S R a-facetWidth S R a) (facetMid S R a+facetWidth S R a) ∧
      ‖z‖ = Sector.sectorLength (‖a‖/2) (facetAngle a z) := by
  have ht : facetParameter a z ∈ facetParameters S R a := ⟨z,hz,rfl⟩
  have hc := facetParameters_compact S R a
  have h₁ := Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left (csInf_le hc.bddBelow ht) (by norm_num : (0:ℝ)≤2))
  have h₂ := Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left (le_csSup hc.bddAbove ht) (by norm_num : (0:ℝ)≤2))
  constructor
  · dsimp [facetAngle,facetMid,facetWidth,facetLower,facetUpper]
    constructor <;> linarith
  · simpa only [facetPoint_parameter ha hz.2,facetAngle] using facetPoint_norm a (facetParameter a z)

end SphericalLogEnergy
