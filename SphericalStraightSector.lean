/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GnomonicRayCalculus
import SphericalPolarGradient
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
open Set Filter Real
open scoped Topology
namespace SphericalLogEnergy
open Sector

theorem facetUnit_angle {a : ℂ} (ha : a≠0) (θ : ℝ) : facetUnit a θ=meridianUnit (a.arg+θ) := by
  have h : ‖a‖ • meridianUnit a.arg = a := by simpa only [meridianUnit,Complex.real_smul,Complex.ofReal_cos,Complex.ofReal_sin] using Complex.norm_mul_cos_add_sin_mul_I a
  have hs : ‖a‖⁻¹ • a = meridianUnit a.arg := by
    calc
      _ = ‖a‖⁻¹ • (‖a‖ • meridianUnit a.arg) := congrArg _ h.symm
      _ = _ := by rw [smul_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha),one_smul]
  rw [facetUnit,hs]
  apply Complex.ext <;> simp [meridianUnit,Complex.mul_re,Complex.mul_im,cos_add,sin_add] <;> ring

theorem placed_on_straight_sector {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    (i : Fin N) {a : ℂ} (ha : a ∈ siteSet X i (densityScale N)) (hne : (facetParameters (↑(siteSet X i (densityScale N))) clipRadius a).Nonempty)
    {s θ : ℝ} (hsl : 0<s) (hsh : s<1)
    (hθ : θ ∈ Icc (facetLower (↑(siteSet X i (densityScale N))) clipRadius a) (facetUpper (↑(siteSet X i (densityScale N))) clipRadius a))
    (hcut : gnomonicRadius (densityScale N) s ≤ sectorLength (‖a‖/2) θ) :
    placedTrial hN X (polarChart (-(X i)) s (a.arg+θ)) =
      trial (‖a‖/2) (facetMid (↑(siteSet X i (densityScale N))) clipRadius a)
        (facetWidth (↑(siteSet X i (densityScale N))) clipRadius a) (gnomonicRadius (densityScale N) s) θ := by
  let S := siteSet X i (densityScale N)
  have hR : 0<clipRadius := by unfold clipRadius radiusSq; positivity
  have hn (b : ℂ) (hb : b ∈ S) : b≠0 := by
    have h := effectiveSites_separated_from_origin hN hs i b ((effectiveSites_finite ..).mem_toFinset.mp hb)
    rintro rfl; rw [norm_zero] at h; exact (not_le.mpr (by positivity)) h
  obtain ⟨hdir,hex,hangle⟩ := facet_angular_interval hn hR ha hne hθ
  rw [polarChart,←facetUnit_angle (hn a ha),placed_on_ray hN hx hs i hsl hsh hdir.1 (hex ▸ hcut)]
  rw [clippedTrialRay_on_facet hn hR hdir.1 (Finset.mem_filter.mpr ⟨ha,hdir.2⟩),facetTrial,hangle]

set_option maxHeartbeats 800000 in
/-- Inside the genuine physical straight sector, the local chart derivatives
are the manuscript derivatives with the exact radial change of variables. -/
theorem physical_sector_derivatives {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N))
    (i : Fin N) {a : ℂ} (ha : a ∈ siteSet X i (densityScale N)) (hne : (facetParameters (↑(siteSet X i (densityScale N))) clipRadius a).Nonempty)
    {s θ : ℝ} (hsl : 0<s) (hsh : s<1)
    (hθ : θ ∈ Ioo (facetLower (↑(siteSet X i (densityScale N))) clipRadius a) (facetUpper (↑(siteSet X i (densityScale N))) clipRadius a))
    (hcut : gnomonicRadius (densityScale N) s < sectorLength (‖a‖/2) θ) :
    let T := trial (‖a‖/2) (facetMid (↑(siteSet X i (densityScale N))) clipRadius a) (facetWidth (↑(siteSet X i (densityScale N))) clipRadius a)
    let ρ := densityScale N
    deriv (fun v => placedTrial hN X (polarChart (-(X i)) v (a.arg+θ))) s=
      deriv (fun r => T r θ) (gnomonicRadius ρ s)*gnomonicSlope ρ s ∧
    deriv (fun t => placedTrial hN X (polarChart (-(X i)) s t)) (a.arg+θ)=
      deriv (fun t => T (gnomonicRadius ρ s) t) θ := by
  let ρ := densityScale N
  let S := siteSet X i ρ
  let d := ‖a‖/2
  let T := trial d (facetMid (↑S) clipRadius a) (facetWidth (↑S) clipRadius a)
  let f := placedTrial hN X
  have hρs := hasDerivAt_gnomonicRadius ρ ⟨hsl.le,hsh⟩
  have θc : cos θ≠0 := (cos_pos_of_mem_Ioo ⟨(Real.neg_pi_div_two_lt_arctan _).trans hθ.1,hθ.2.trans (Real.arctan_lt_pi_div_two _)⟩).ne'
  have hcont : ContinuousAt (sectorLength d) θ := by unfold sectorLength; fun_prop (disch := exact θc)
  have hangle : (fun t => f (polarChart (-(X i)) s (a.arg+t))) =ᶠ[𝓝 θ] (fun t => T (gnomonicRadius ρ s) t) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2,continuousAt_const.eventually_lt hcont hcut] with t ht hrad
    exact placed_on_straight_sector hN hx hs i ha hne hsl hsh ⟨ht.1.le,ht.2.le⟩ hrad.le
  have hradius : (fun v => f (polarChart (-(X i)) v (a.arg+θ))) =ᶠ[𝓝 s] (fun v => T (gnomonicRadius ρ v) θ) := by
    filter_upwards [Ioo_mem_nhds hsl hsh,hρs.continuousAt.eventually_lt continuousAt_const hcut] with v hv hr
    exact placed_on_straight_sector hN hx hs i ha hne hv.1 hv.2 ⟨hθ.1.le,hθ.2.le⟩ hr.le
  constructor
  · have hρ : 0<ρ := by unfold ρ densityScale; positivity
    exact hradius.deriv_eq.trans (deriv_comp_gnomonicRadius hρ ⟨hsl,hsh⟩ (fun r => T r θ))
  · let H := fun t => f (polarChart (-(X i)) s t)
    have he := deriv_comp_const_add H a.arg θ
    exact he.symm.trans hangle.deriv_eq

/-- Exact coefficients for pushing both components of the physical Dirichlet
integral from the stereographic radius to the gnomonic lattice radius. -/
theorem gnomonic_dirichlet_density {ρ s : ℝ} (hρ : 0<ρ) (hs : s ∈ Ioo 0 1) (radial angular : ℝ) :
    let r := gnomonicRadius ρ s
    let a := gnomonicFactor ρ r
    s*((radial*gnomonicSlope ρ s)^2+(angular/s)^2) =
      gnomonicSlope ρ s*(r*a*radial^2+angular^2/(r*a)) := by
  have hd : 0<1-s^2 := by nlinarith [mul_pos (sub_pos.mpr hs.2) (by linarith [hs.1] : 0<1+s)]
  dsimp only
  rw [gnomonicFactor_eq hρ ⟨hs.1.le,hs.2⟩]
  unfold gnomonicSlope gnomonicRadius
  field_simp [hρ.ne',hs.1.ne',hd.ne']

end SphericalLogEnergy
