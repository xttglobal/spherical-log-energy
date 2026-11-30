/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClippedFacetEndpoints
import SphericalCellCoordinates

noncomputable section
open Set Real Metric
open scoped InnerProductSpace
namespace SphericalLogEnergy

theorem interior_facet_witness {S : Set ℂ} {R : ℝ} {a : ℂ} (ha : a≠0)
    (hn : ∀ b ∈ S, b≠0) (hw : 0<facetWidth S R a) :
    ∃ z ∈ facetPoints S R a, ‖z‖<R ∧ ∀ b ∈ S, b≠a → 2*⟪z,b⟫_ℝ<‖b‖^2 := by
  let T := facetParameters S R a
  let l := sInf T
  let h := sSup T
  have hlt : l<h := by
    by_contra! hbad
    have hle := Real.arctan_strictMono.monotone (by linarith : 2*h≤2*l)
    unfold facetWidth facetLower facetUpper at hw
    change 0<(arctan (2*h)-arctan (2*l))/2 at hw
    linarith
  have hne : T.Nonempty := by
    by_contra h'
    have e := Set.not_nonempty_iff_eq_empty.mp h'
    change sInf T < sSup T at hlt
    simp [e] at hlt
  let t := (l+h)/2
  let z := facetPoint a t
  have hl : l<t := by dsimp [t]; linarith
  have hh : t<h := by dsimp [t]; linarith
  have ht : t ∈ T := by
    rw [show T=Icc l h from facetParameters_interval _ _ ha hne]
    exact ⟨hl.le,hh.le⟩
  have hz := (facetParameter_mem_iff ha _).mp ht
  have hlθ : facetLower S R a < facetAngle a z := by
    rw [facetAngle,facetParameter_facetPoint ha]; exact Real.arctan_strictMono (by linarith)
  have hhθ : facetAngle a z < facetUpper S R a := by
    rw [facetAngle,facetParameter_facetPoint ha]; exact Real.arctan_strictMono (by linarith)
  have interior : ¬(facetAngle a z=facetMid S R a+facetWidth S R a ∨ facetAngle a z=facetMid S R a-facetWidth S R a) := by
    dsimp only [facetMid,facetWidth]
    rintro (he | he) <;> linarith
  refine ⟨z,hz,lt_of_le_of_ne (clippedPlanarCell_mem.mp hz.1).1 (fun h => interior (shared_circle_is_endpoint ha hz h)),?_⟩
  intro b hb hne
  exact lt_of_le_of_ne ((clippedPlanarCell_mem.mp hz.1).2 b hb) (fun he =>
    interior (shared_facet_is_endpoint ha (hn b hb) hne.symm hb hz ⟨hz.1,he⟩))

def inverseGnomonicRadius (ρ r : ℝ) := r/(ρ+sqrt (ρ^2+r^2))

theorem inverseGnomonicRadius_spec {ρ r : ℝ} (hρ : 0<ρ) (hr : 0≤r) :
    inverseGnomonicRadius ρ r ∈ Ico 0 1 ∧ gnomonicRadius ρ (inverseGnomonicRadius ρ r)=r := by
  let b := sqrt (ρ^2+r^2)
  have hb : b^2=ρ^2+r^2 := sq_sqrt (by positivity)
  have hbr : r≤b := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ρ])
  have hd : 0<ρ+b := by linarith
  have hl : r/(ρ+b)<1 := (div_lt_one hd).mpr (by linarith)
  have hn : 0≤r/(ρ+b) := div_nonneg hr hd.le
  refine ⟨⟨hn,hl⟩,?_⟩
  have hpos : 0<1-(r/(ρ+b))^2 := by nlinarith [mul_pos (sub_pos.mpr hl) (show 0<1+r/(ρ+b) by linarith)]
  change 2*ρ*(r/(ρ+b))/(1-(r/(ρ+b))^2)=r
  apply (div_eq_iff hpos.ne').mpr
  field_simp [hd.ne']
  nlinarith only [congrArg (fun t : ℝ => r*t) hb]

theorem gnomonic_onto_disk {ρ : ℝ} (hρ : 0<ρ) (z : ℂ) :
    ∃ w : ℂ, ‖w‖<1 ∧ gnomonic ρ w=z := by
  by_cases hz : z=0
  · exact ⟨0,by simp,by simp [gnomonic,hz]⟩
  let s := inverseGnomonicRadius ρ ‖z‖
  let u := flatDirection z
  obtain ⟨hs,hr⟩ := inverseGnomonicRadius_spec hρ (norm_nonneg z)
  have hu : ‖u‖=1 := flatDirection_unit hz
  have he : ‖s • u‖=s := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,hu,mul_one]
  refine ⟨s • u,he.trans_lt hs.2,?_⟩
  rw [gnomonic,he,smul_smul,show 2*ρ/(1-s^2)*s=gnomonicRadius ρ s by unfold gnomonicRadius; ring,
    hr,flatDirection_recovers]

theorem gnomonic_distance_gap (p : Point) {ρ : ℝ} (hρ : 0<ρ) {z : ℂ} (hz : ‖z‖<1) (w : ℂ) :
    dist (chartPoint p z) (chartPoint p w)^2-dist (chartPoint p z) (chartPoint p 0)^2 =
      (1-‖z‖^2)/((1+‖z‖^2)*(1+‖w‖^2)*ρ^2) *
        (‖effectiveSite ρ w‖^2-2*⟪gnomonic ρ z,effectiveSite ρ w⟫_ℝ) := by
  have hd : 0<1-‖z‖^2 := by nlinarith [mul_pos (sub_pos.mpr hz) (by positivity : 0<1+‖z‖)]
  rw [chord_dist_sq,chord_dist_sq,sub_zero,norm_zero,zero_pow (by decide : 2≠0),add_zero,mul_one,
    norm_sub_sq_real,effectiveSite,gnomonic,real_inner_smul_left,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp [hd.ne',hρ.ne']
  ring

/-- Every straight clipped facet of positive angular width is charged to a
genuine, strictly exposed unordered pair of the original physical sites. -/
theorem physical_facet_strictly_exposed {N : ℕ} (hN : 0<N) {X : Configuration N} (hx : Function.Injective X)
    (hs : Separated X (2/sqrt N)) (i : Fin N) {a : ℂ} (ha : a ∈ effectiveSites X i (densityScale N))
    (hw : 0<facetWidth (effectiveSites X i (densityScale N)) clipRadius a) :
    ∃ j : Fin N, j ≠ i ∧ ∃ w : ℂ, chartPoint (-(X i)) w=X j ∧ effectiveSite (densityScale N) w=a ∧
      ∃ y : Point, ⟪(y:Space),(X i:Space)⟫_ℝ=⟪(y:Space),(X j:Space)⟫_ℝ ∧
        ∀ k, k ≠ i → k ≠ j → ⟪(y:Space),(X k:Space)⟫_ℝ<⟪(y:Space),(X i:Space)⟫_ℝ := by
  let ρ := densityScale N
  let S := effectiveSites X i ρ
  have hp : 0<ρ := by unfold ρ densityScale; positivity
  have hn (b : ℂ) (hb : b ∈ S) : b≠0 := by
    have e := effectiveSites_separated_from_origin hN hs i b hb
    rintro rfl; rw [norm_zero] at e; exact (not_le.mpr (by positivity)) e
  obtain ⟨z,hz,_,hb⟩ := interior_facet_witness (hn a ha) hn hw
  obtain ⟨v,hv,he⟩ := gnomonic_onto_disk hp z
  obtain ⟨w,⟨j,hji,hj⟩,haw⟩ := ha
  let p := -(X i)
  let y := chartPoint p v
  have hzero : chartPoint p 0=X i := by simp [p,chartPoint_zero]
  have hgap (w' : ℂ) := gnomonic_distance_gap p hp hv w'
  have hz0 := hgap w
  rw [he,haw,show 2*⟪z,a⟫_ℝ=‖a‖^2 from hz.2,sub_self,mul_zero,hzero,hj] at hz0
  refine ⟨j,hji,w,hj,haw,y,?_,?_⟩
  · rw [←siteCosine_eq_inner,←siteCosine_eq_inner]
    unfold siteCosine; dsimp only [y]; linarith
  · intro k hki hkj
    by_cases hk : X k=p
    · have hpos : 0<siteCosine (X i) y := by
        rw [show y=chartPoint (-(X i)) v from rfl,siteCosine_chart]
        exact div_pos (by nlinarith [mul_pos (sub_pos.mpr hv) (by positivity : 0<1+‖v‖)]) (by positivity)
      rw [siteCosine_eq_inner] at hpos
      rw [hk,show (p:Space)= -(X i:Space) from rfl,inner_neg_right]
      linarith
    · obtain ⟨b,hbk⟩ := exists_chartPoint p (X k) hk
      have hb' : effectiveSite ρ b ∈ S := ⟨b,⟨k,hki,hbk⟩,rfl⟩
      have hne : effectiveSite ρ b ≠ a := by
        intro heq
        have eqw : b=w := (smul_right_injective ℂ (by positivity : 2*ρ ≠ 0)) (heq.trans haw.symm)
        exact hkj (hx (hbk.symm.trans (eqw ▸ hj)))
      have hsquare := hgap b
      rw [he,hzero,hbk] at hsquare
      have hd : 0<1-‖v‖^2 := by nlinarith [mul_pos (sub_pos.mpr hv) (by positivity : 0<1+‖v‖)]
      have hfactor : 0<(1-‖v‖^2)/((1+‖v‖^2)*(1+‖b‖^2)*ρ^2) := div_pos hd (by positivity)
      have hlt := mul_pos hfactor
        (sub_pos.mpr (hb _ hb' hne))
      rw [←siteCosine_eq_inner,←siteCosine_eq_inner]
      unfold siteCosine; dsimp only [y]; linarith

end SphericalLogEnergy
