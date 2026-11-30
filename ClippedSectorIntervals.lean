/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedDirectionSets
import SphericalGradientGreen

noncomputable section
open Set Metric Real
open scoped InnerProductSpace
namespace SphericalLogEnergy

def facetUnit (a : ℂ) (θ : ℝ) := (‖a‖⁻¹ • a)*meridianUnit θ

theorem norm_facetUnit {a : ℂ} (ha : a ≠ 0) (θ : ℝ) : ‖facetUnit a θ‖=1 := by
  rw [facetUnit,norm_mul,norm_meridianUnit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha),mul_one]

theorem facet_polar_point {a : ℂ} (ha : a ≠ 0) {θ : ℝ} (hc : 0<cos θ) :
    Sector.sectorLength (‖a‖/2) θ • facetUnit a θ=facetPoint a (tan θ/2) := by
  have hn := norm_ne_zero_iff.mpr ha
  rw [facetUnit,facetPoint,Sector.sectorLength,meridianUnit]
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.mul_im,Complex.smul_re,Complex.smul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,smul_eq_mul]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hn,hc.ne']
    ring
  · simp only [Complex.mul_re,Complex.mul_im,Complex.smul_re,Complex.smul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,smul_eq_mul]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hn,hc.ne']
    ring

theorem facetPoint_recovers_exit {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {R : ℝ} (hR : 0<R)
    {a u : ℂ} (ha : a ∈ S) (hu : ‖u‖=1) {r : ℝ} (hr : 0<r)
    (hp : r • u ∈ facetPoints (↑S) R a) : cellExit S R u=r := by
  have he : 2*r*⟪u,a⟫_ℝ=‖a‖^2 := by
    have hh : 2*⟪r • u,a⟫_ℝ=‖a‖^2 := hp.2
    rwa [real_inner_smul_left,←mul_assoc] at hh
  have hp' := (clippedPlanarCell_mem.mp (cellExit_mem S hn hR hu)).2 a ha
  rw [real_inner_smul_left] at hp'
  have hna := sq_pos_of_pos (norm_pos_iff.mpr (hn a ha))
  have hsign : 0<⟪u,a⟫_ℝ := pos_of_mul_pos_right (he ▸ hna) (by positivity : 0≤2*r)
  exact le_antisymm ((mul_le_mul_iff_left₀ hsign).mp (by nlinarith [hp',he])) ((clipped_cell_on_ray S hn hR hu hr.le).mp hp.1)

/-- The true facet is swept exactly once by its chart angle between the
angles of its two vertices. Each such ray exits the cell at d/cos θ. -/
theorem facet_angular_interval {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {R : ℝ} (hR : 0<R)
    {a : ℂ} (ha : a ∈ S) (hne : (facetParameters (↑S) R a).Nonempty)
    {θ : ℝ} (hθ : θ ∈ Icc (facetLower (↑S) R a) (facetUpper (↑S) R a)) :
    let u := facetUnit a θ
    u ∈ facetDirections S R a ∧ cellExit S R u=Sector.sectorLength (‖a‖/2) θ ∧
      facetAngle a (cellExit S R u • u)=θ := by
  let T := facetParameters (↑S) R a
  have htime : -(π/2) < θ ∧ θ<π/2 := ⟨(Real.neg_pi_div_two_lt_arctan _).trans_le hθ.1,hθ.2.trans_lt (Real.arctan_lt_pi_div_two _)⟩
  have hcos := cos_pos_of_mem_Ioo htime
  have hθ' := Real.arctan_tan htime.1 htime.2
  have hl := Real.arctan_strictMono.le_iff_le.mp (hθ.1.trans_eq hθ'.symm)
  have hh := Real.arctan_strictMono.le_iff_le.mp (hθ'.trans_le hθ.2)
  have ht : tan θ/2 ∈ T := by
    dsimp only [T]
    rw [facetParameters_interval _ _ (hn a ha) hne]
    exact ⟨by linarith,by linarith⟩
  have hmem := (facetParameter_mem_iff (hn a ha) _).mp ht
  let L := Sector.sectorLength (‖a‖/2) θ
  have hL : 0<L := div_pos (half_pos (norm_pos_iff.mpr (hn a ha))) hcos
  have he := facet_polar_point (hn a ha) hcos
  have hmg : L • facetUnit a θ ∈ facetPoints (↑S) R a := he ▸ hmem
  have hu := norm_facetUnit (hn a ha) θ
  have hrad := facetPoint_recovers_exit hn hR ha hu hL hmg
  refine ⟨⟨hu,hrad ▸ hmg.2⟩,hrad,?_⟩
  rw [hrad,he,facetAngle,facetParameter_facetPoint (hn a ha)]
  rwa [show 2*(tan θ/2)=tan θ by ring]

theorem facetDirections_parametrized {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {R : ℝ} (hR : 0<R)
    {a u : ℂ} (ha : a ∈ S) (hu : u ∈ facetDirections S R a) :
    ∃ θ ∈ Icc (facetLower (↑S) R a) (facetUpper (↑S) R a), facetUnit a θ=u := by
  let z := cellExit S R u • u
  have hz : z ∈ facetPoints (↑S) R a := ⟨cellExit_mem S hn hR hu.1,hu.2⟩
  let θ := facetAngle a z
  have hgeom := facet_geometry (hn a ha) hz
  have hθ : θ ∈ Icc (facetLower (↑S) R a) (facetUpper (↑S) R a) := by
    obtain ⟨hl,hh⟩ := hgeom.1
    dsimp only [facetMid,facetWidth] at hl hh
    exact ⟨by dsimp [θ]; linarith,by dsimp [θ]; linarith⟩
  refine ⟨θ,hθ,?_⟩
  have he := facet_polar_point (hn a ha) (Real.cos_arctan_pos (2*facetParameter a z))
  change Sector.sectorLength (‖a‖/2) θ • facetUnit a θ = _ at he
  change Sector.sectorLength (‖a‖/2) θ • facetUnit a θ = facetPoint a (tan (arctan (2*facetParameter a z))/2) at he
  rw [Real.tan_arctan] at he
  rw [show 2*facetParameter a z/2=facetParameter a z by ring,facetPoint_parameter (hn a ha) hz.2] at he
  have hnorm : ‖z‖=cellExit S R u := by simp [z,hu.1,abs_of_pos (cellExit_pos S hR u)]
  have hlen : ‖z‖=Sector.sectorLength (‖a‖/2) θ := hgeom.2
  rw [←hlen,hnorm] at he
  exact (smul_right_injective ℂ (cellExit_pos S hR u).ne') he

end SphericalLogEnergy
