/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedSectorIntervals
import SphericalCellCoordinates

noncomputable section
open Set Filter Real Metric MeasureTheory Finset
open scoped Topology
namespace SphericalLogEnergy

def endpointDirections (S : Finset ℂ) (R : ℝ) : Finset ℂ :=
  S.biUnion fun a => {flatDirection (facetPoint a (sInf (facetParameters (↑S) R a))),
    flatDirection (facetPoint a (sSup (facetParameters (↑S) R a)))}

private theorem endpoint_recorded {S : Finset ℂ} {a u : ℂ} {R : ℝ} (hR : 0<R) (ha : a ∈ S) (ha₀ : a≠0)
    (hu : u ∈ facetDirections S R a)
    (h : facetAngle a (cellExit S R u • u)=facetMid (↑S) R a+facetWidth (↑S) R a ∨
      facetAngle a (cellExit S R u • u)=facetMid (↑S) R a-facetWidth (↑S) R a) : u ∈ endpointDirections S R := by
  let z := cellExit S R u • u
  let T := facetParameters (↑S) R a
  have hr := cellExit_pos S hR u
  have hdir : flatDirection z=u := by
    have hz : ‖z‖=cellExit S R u := by simp [z,hu.1,abs_of_pos hr]
    rw [flatDirection,hz,show z=cellExit S R u • u from rfl,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hp : facetPoint a (facetParameter a z)=z := facetPoint_parameter ha₀ hu.2
  apply mem_biUnion.mpr
  refine ⟨a,ha,?_⟩
  rcases h with h|h
  · have he : facetAngle a z=facetUpper (↑S) R a := by dsimp only [facetMid,facetWidth] at h; change facetAngle a (cellExit S R u • u)=_; linarith
    have ht := Real.arctan_strictMono.injective he
    change 2*facetParameter a z=2*sSup T at ht
    have htp : facetParameter a z=sSup T := by linarith
    exact mem_insert_of_mem (mem_singleton.mpr (by rw [←htp,hp,hdir]))
  · have he : facetAngle a z=facetLower (↑S) R a := by dsimp only [facetMid,facetWidth] at h; change facetAngle a (cellExit S R u • u)=_; linarith
    have ht := Real.arctan_strictMono.injective he
    change 2*facetParameter a z=2*sInf T at ht
    have htp : facetParameter a z=sInf T := by linarith
    exact mem_insert.mpr (Or.inl (by rw [←htp,hp,hdir]))

def sectorDirections (S : Finset ℂ) (R : ℝ) : Option (↑S:Type) → Set ℂ
  | none => circleDirections S R
  | some a => facetDirections S R a

theorem unique_sector_off_endpoints {S : Finset ℂ} (hn : ∀ a ∈ S, a≠0) {R : ℝ} (hR : 0<R)
    {u : ℂ} (hu : ‖u‖=1) (he : u ∉ endpointDirections S R) :
    ∃! k, u ∈ sectorDirections S R k := by
  have hcircle {a : (↑S:Type)} (h₁ : u ∈ facetDirections S R a) (h₂ : u ∈ circleDirections S R) : False := by
    let z := cellExit S R u • u
    have hz : z ∈ facetPoints (↑S) R a := ⟨cellExit_mem S hn hR hu,h₁.2⟩
    have hal := h₂.2
    have hlen : ‖z‖=R := by simp [z,hu,abs_of_pos (cellExit_pos S hR u),hal,hR.le]
    exact he (endpoint_recorded hR a.property (hn a a.property) h₁ (shared_circle_is_endpoint (hn a a.property) hz hlen))
  have hstraight {a b : (↑S:Type)} (h₁ : u ∈ facetDirections S R a) (h₂ : u ∈ facetDirections S R b) : a=b := by
    by_contra hne
    let z := cellExit S R u • u
    have hz₁ : z ∈ facetPoints (↑S) R a := ⟨cellExit_mem S hn hR hu,h₁.2⟩
    have hz₂ : z ∈ facetPoints (↑S) R b := ⟨hz₁.1,h₂.2⟩
    exact he (endpoint_recorded hR a.property (hn a a.property) h₁
      (shared_facet_is_endpoint (hn a a.property) (hn b b.property) (fun e => hne (Subtype.ext e)) b.property hz₁ hz₂))
  obtain h|⟨a,ha,h⟩ := cellExit_active S hn hR u
  · refine ⟨none,⟨hu,h⟩,?_⟩
    rintro (_|b) hb
    · rfl
    · exact (hcircle hb ⟨hu,h⟩).elim
  · let b : (↑S:Type) := ⟨a,ha⟩
    have hba : u ∈ facetDirections S R b := ⟨hu,h⟩
    refine ⟨some b,hba,?_⟩
    rintro (_|d) hd
    · exact (hcircle hba hd).elim
    · exact congrArg some (hstraight hd hba)

theorem ae_unique_physical_sector (S : Finset ℂ) (hn : ∀ a ∈ S, a≠0) {R : ℝ} (hR : 0<R) :
    ∀ᵐ θ ∂volume.restrict (Ioo (-π) π), ∃! k, meridianUnit θ ∈ sectorDirections S R k := by
  let T := (endpointDirections S R).image Complex.arg
  have hnull : (volume : Measure ℝ) (T : Set ℝ)=0 := T.finite_toSet.measure_zero _
  have ht : ∀ᵐ θ ∂volume, θ ∉ T := compl_mem_ae_iff.mpr hnull
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem measurableSet_Ioo] with θ hθ hθb
  apply unique_sector_off_endpoints hn hR (norm_meridianUnit θ)
  intro he
  have hargs := Finset.mem_image_of_mem Complex.arg he
  rw [show (meridianUnit θ).arg=θ from by simpa only [meridianUnit,Complex.ofReal_cos,Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I ⟨hθb.1,hθb.2.le⟩] at hargs
  exact hθ hargs

end SphericalLogEnergy
