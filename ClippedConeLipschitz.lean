/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalLipschitzGluing
import SphericalCellCoordinates

noncomputable section
open Set Metric Real Filter
open scoped Topology NNReal
namespace SphericalLogEnergy

/-- Existence of an ordinary Lipschitz bound on a specified physical patch. -/
def HasLipschitzBoundOn {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] (f : E → F) (s : Set E) :=
  ∃ K : ℝ≥0, LipschitzOnWith K f s

namespace HasLipschitzBoundOn
variable {E F U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace U]
variable {s : Set E} {t : Set F} {f : E → F} {g : F → U}

theorem mono (hf : HasLipschitzBoundOn f s) {A : Set E} (ha : A ⊆ s) : HasLipschitzBoundOn f A := by
  obtain ⟨K,h⟩ := hf; exact ⟨K,h.mono ha⟩

theorem comp (hg : HasLipschitzBoundOn g t) (hf : HasLipschitzBoundOn f s) (h : MapsTo f s t) :
    HasLipschitzBoundOn (g ∘ f) s := by
  obtain ⟨K,hK⟩ := hf; obtain ⟨L,hL⟩ := hg; exact ⟨L*K,hL.comp hK h⟩

theorem prod {g : E → U} (hf : HasLipschitzBoundOn f s) (hg : HasLipschitzBoundOn g s) :
    HasLipschitzBoundOn (fun x => (f x,g x)) s := by
  obtain ⟨K,hK⟩ := hf; obtain ⟨L,hL⟩ := hg; exact ⟨max K L,hK.prodMk hL⟩

theorem congr (hf : HasLipschitzBoundOn f s) {g : E → F} (h : EqOn g f s) : HasLipschitzBoundOn g s := by
  obtain ⟨K,hK⟩ := hf
  exact ⟨K,LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by rw [h hx,h hy]; exact hK.dist_le_mul x hx y hy)⟩

theorem const (c : F) : HasLipschitzBoundOn (fun _ : E => c) s :=
  ⟨0,(LipschitzWith.const c).lipschitzOnWith⟩

theorem add {f g : E → ℝ} (hf : HasLipschitzBoundOn f s) (hg : HasLipschitzBoundOn g s) :
    HasLipschitzBoundOn (fun x => f x+g x) s := by
  obtain ⟨K,hK⟩ := hf; obtain ⟨L,hL⟩ := hg; exact ⟨K+L,hK.add hL⟩

theorem sub {f g : E → ℝ} (hf : HasLipschitzBoundOn f s) (hg : HasLipschitzBoundOn g s) :
    HasLipschitzBoundOn (fun x => f x-g x) s := by
  obtain ⟨K,hK⟩ := hf; obtain ⟨L,hL⟩ := hg; exact ⟨K+L,hK.sub hL⟩

theorem mul {f g : E → ℝ} (hs : IsCompact s) (hf : HasLipschitzBoundOn f s) (hg : HasLipschitzBoundOn g s) :
    HasLipschitzBoundOn (fun x => f x*g x) s := by
  obtain ⟨K,hK⟩ := hf
  obtain ⟨L,hL⟩ := hg
  obtain ⟨U,hU⟩ := (hs.image_of_continuousOn hK.continuousOn.norm).bddAbove
  obtain ⟨V,hV⟩ := (hs.image_of_continuousOn hL.continuousOn.norm).bddAbove
  refine ⟨(max U 0 * L+max V 0*K).toNNReal,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hu : |f x|≤max U 0 := (hU ⟨x,hx,rfl⟩).trans (le_max_left ..)
  have hv : |g y|≤max V 0 := (hV ⟨y,hy,rfl⟩).trans (le_max_left ..)
  have h₁ := mul_le_mul hu (hL.dist_le_mul x hx y hy) (dist_nonneg) (le_max_right _ _)
  have h₂ := mul_le_mul hv (hK.dist_le_mul x hx y hy) (dist_nonneg) (le_max_right _ _)
  rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq,show f x*g x-f y*g y =
    f x*(g x-g y)+g y*(f x-f y) by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  simp only [Real.dist_eq] at h₁ h₂
  linarith

theorem smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsCompact s) {f : E → F} (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) : HasLipschitzBoundOn f s := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro x hx
  obtain ⟨K,V,hV,hK⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,hK⟩

end HasLipschitzBoundOn

/-- Multiplication by the radius makes a bounded Lipschitz function of direction
and radius Lipschitz at the tip of a cone. Direction zero is unconstrained. -/
theorem radial_cone_lipschitz {A : Set ℂ} (hA : IsCompact A) {R : ℝ} (hR : 0≤R)
    (P : ℝ × ℂ → ℝ) (hP : HasLipschitzBoundOn P (Set.Icc 0 R ×ˢ A)) :
    HasLipschitzBoundOn (fun z : ℂ => ‖z‖*P (‖z‖,flatDirection z))
      {z | ‖z‖≤R ∧ (z=0 ∨ flatDirection z ∈ A)} := by
  obtain ⟨K,hK⟩ := hP
  have hcompact : IsCompact (Set.Icc 0 R ×ˢ A) := isCompact_Icc.prod hA
  obtain ⟨B,hB⟩ := (hcompact.image_of_continuousOn hK.continuousOn.norm).bddAbove
  let C := max B 0
  have hC : 0≤C := le_max_right ..
  have bound {z : ℂ} (hr : ‖z‖≤R) (hu : flatDirection z ∈ A) : |P (‖z‖,flatDirection z)|≤C :=
    (hB ⟨(‖z‖,flatDirection z),⟨⟨norm_nonneg _,hr⟩,hu⟩,rfl⟩).trans (le_max_left ..)
  let M : ℝ := C+(R+2)*K
  have hM : 0≤M := by dsimp [M]; positivity
  refine ⟨M.toNNReal,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [Real.coe_toNNReal _ hM,Real.dist_eq]
  have aux {x y : ℂ} (hx : ‖x‖≤R ∧ (x=0 ∨ flatDirection x ∈ A)) (hy : ‖y‖≤R ∧ (y=0 ∨ flatDirection y ∈ A))
      (hxy : ‖x‖≤‖y‖) : |‖x‖*P (‖x‖,flatDirection x)-‖y‖*P (‖y‖,flatDirection y)| ≤ M*dist x y := by
    by_cases he : y=0
    · subst y; have hx' : x=0 := norm_le_zero_iff.mp (by simpa using hxy)
      simp [hx']
    have huy := hy.2.resolve_left he
    have hnorm := abs_norm_sub_norm_le x y
    have hterm := mul_le_mul hnorm (bound hy.1 huy) (abs_nonneg _) (norm_nonneg _)
    have hcoord : ‖x‖*dist (flatDirection x) (flatDirection y) ≤ 2*dist x y := by
      have heq : (‖x‖ : ℝ) • (flatDirection x-flatDirection y) =
          (x-y)+(‖y‖-‖x‖) • flatDirection y := by
        rw [smul_sub,flatDirection_recovers,sub_smul,flatDirection_recovers]; abel
      rw [dist_eq_norm,← Real.norm_of_nonneg (norm_nonneg x),←norm_smul,heq]
      have hb := norm_add_le (x-y) ((‖y‖-‖x‖) • flatDirection y)
      rw [norm_smul,Real.norm_eq_abs,flatDirection_unit he,mul_one,abs_sub_comm] at hb
      rw [dist_eq_norm]
      linarith
    by_cases hx0 : x=0
    · subst x; simp only [norm_zero,zero_mul,zero_sub,abs_neg,abs_mul,abs_of_nonneg (norm_nonneg _),dist_zero_left] at *
      dsimp [M]
      nlinarith only [mul_le_mul_of_nonneg_left (bound hy.1 huy) (norm_nonneg y),mul_nonneg (show 0≤(R+2)*(K:ℝ) by positivity) (norm_nonneg y)]
    have hux := hx.2.resolve_left hx0
    have hp := hK.dist_le_mul (‖x‖,flatDirection x) ⟨⟨norm_nonneg _,hx.1⟩,hux⟩
      (‖y‖,flatDirection y) ⟨⟨norm_nonneg _,hy.1⟩,huy⟩
    have hD : ‖x‖*dist (‖x‖,flatDirection x) (‖y‖,flatDirection y) ≤ (R+2)*dist x y := by
      rw [Prod.dist_eq,mul_max_of_nonneg _ _ (norm_nonneg x),max_le_iff]
      have ha := mul_le_mul hx.1 hnorm (abs_nonneg _) hR
      constructor <;> simp only [Real.dist_eq]
      · rw [← dist_eq_norm] at ha; linarith [(dist_nonneg : 0≤dist x y)]
      · nlinarith [mul_nonneg hR ((dist_nonneg : 0≤dist x y))]
    have h₁ := mul_le_mul_of_nonneg_left hp (norm_nonneg x)
    have h₂ := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg K)
    rw [Real.dist_eq] at h₁
    rw [show ‖x‖*P (‖x‖,flatDirection x)-‖y‖*P (‖y‖,flatDirection y) =
      ‖x‖*(P (‖x‖,flatDirection x)-P (‖y‖,flatDirection y))+(‖x‖-‖y‖)*P (‖y‖,flatDirection y) by ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg (norm_nonneg _)]
    dsimp [M]
    rw [← dist_eq_norm] at hterm
    linarith
  rcases le_total ‖x‖ ‖y‖ with xy|yx
  · exact aux hx hy xy
  · rw [abs_sub_comm,dist_comm]; exact aux hy hx yx

end SphericalLogEnergy
