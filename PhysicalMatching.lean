/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysicalNodeInputs
import NodeRealArithmetic

noncomputable section
namespace SphericalLogEnergy.Sector
open Finset

private theorem horner_agrees {a b : ℕ → ℝ} {M : ℕ} (h : ∀ k < M,a k=b k)
    (x : ℝ) {j n : ℕ} (hn : j+n<M) : horner a x j n = horner b x j n := by
  rw [horner_sum,horner_sum]
  apply sum_congr rfl
  intro i hi
  rw [h (j+i) (by have := mem_range.mp hi; omega)]

private theorem derivative_agrees {a b : ℕ → ℝ} {M : ℕ} (h : ∀ k < M,a k=b k)
    (x : ℝ) (n : ℕ) (hn : n+1<M) : differentiatedHorner a x n = differentiatedHorner b x n := by
  apply horner_agrees (M:=n+1) _ _ (by omega)
  intro k hk
  rw [h (k+1) (by omega)]

theorem weighted_coefficients (c : NodeParameters) (cc sc : ℕ → ℝ)
    (hc : ∀ j<13,cc j=c.cc j) (hs : ∀ j<9,sc j=c.sc j)
    (u : QuadratureSample) (d m w : ℝ) :
    ({c with cc:=cc,sc:=sc}:NodeParameters).weighted u d m w = c.weighted u d m w := by
  have h₁ (y : ℝ) := horner_agrees hc y (j:=0) (n:=12) (by decide)
  have h₂ (y : ℝ) := horner_agrees hs y (j:=0) (n:=8) (by decide)
  have h₃ (y : ℝ) := derivative_agrees hc y 11 (by decide)
  have h₄ (y : ℝ) := derivative_agrees hs y 7 (by decide)
  simp only [NodeParameters.weighted,NodeParameters.modes,NodeParameters.trace,NodeParameters.slope,
    NodeParameters.product,h₁,h₂,h₃,h₄]

theorem node_physical_value (h : CalibrationEnclosures) (i : Fin 96) (x : Fin 3 → ℝ) (V : ℕ → ℝ)
    (hv : ∀ j<69,V j=localPhysical h i x j) :
    realArithmetic.weighted V = Gauss.weight i*latticeModel.integrand (x 0) (x 1) (x 2) (Gauss.node i) := by
  let c := localParameters V
  have hc (j : ℕ) (hj : j<13) : c.cc j = physicalParameters.cc j := by
    change V (9+j) = cosinePolynomial.coeff j
    rw [hv _ (by omega)]
    unfold localPhysical fullSlot
    simp only [dif_neg (show ¬9+j<3 by omega),if_neg (show ¬9+j<5 by omega),
      if_neg (show ¬9+j<9 by omega),if_pos (show 9+j<43 by omega),show 9+j+2-3=8+j by omega]
    exact archived_cc h ⟨j,hj⟩
  have hs (j : ℕ) (hj : j<9) : c.sc j = physicalParameters.sc j := by
    change V (22+j) = thetaPolynomial.coeff j
    rw [hv _ (by omega)]
    unfold localPhysical fullSlot
    simp only [dif_neg (show ¬22+j<3 by omega),if_neg (show ¬22+j<5 by omega),
      if_neg (show ¬22+j<9 by omega),if_pos (show 22+j<43 by omega),show 22+j+2-3=21+j by omega]
    exact archived_sc h ⟨j,hj⟩
  have hh (j : Fin 12) : c.harmonic j = physicalParameters.harmonic j := by
    have hj := j.isLt
    change V (31+j.val) = latticeModel.harmonic j
    rw [hv _ (by omega)]
    unfold localPhysical fullSlot
    simp only [dif_neg (show ¬31+j.val<3 by omega),if_neg (show ¬31+j.val<5 by omega),
      if_neg (show ¬31+j.val<9 by omega),if_pos (show 31+j.val<43 by omega),
      show 31+j.val+2-3=30+j.val by omega]
    exact archived_harmonic h j
  have hparams : c = {physicalParameters with cc:=c.cc,sc:=c.sc} := by
    have v3 := hv 3 (by decide)
    have v4 := hv 4 (by decide)
    have v5 := hv 5 (by decide)
    have v6 := hv 6 (by decide)
    have v7 := hv 7 (by decide)
    have v8 := hv 8 (by decide)
    have maps : c.harmonic = physicalParameters.harmonic := funext hh
    change NodeParameters.mk (V 6) (V 7) (V 8) c.cc c.sc c.harmonic (V 5) (V 3) (V 4) = _
    rw [v3,v4,v5,v6,v7,v8,maps]
    rfl
  obtain ⟨hx,hw,hcos,hsin⟩ := localPhysical_sample h i x
  have sample : localSample V = physicalSample i := by
    have cu : (fun k : Fin 12 => V (45+k.val)) = (physicalSample i).cosines :=
      funext (fun k => (hv _ (by have := k.isLt; omega)).trans (hcos k))
    have su : (fun k : Fin 12 => V (57+k.val)) = (physicalSample i).sines :=
      funext (fun k => (hv _ (by have := k.isLt; omega)).trans (hsin k))
    unfold localSample
    rw [(hv 43 (by decide)).trans hx,(hv 44 (by decide)).trans hw,cu,su]
  have hh₀ : V 0=x 0 := hv 0 (by decide)
  have hh₁ : V 1=x 1 := hv 1 (by decide)
  have hh₂ : V 2=x 2 := hv 2 (by decide)
  rw [real_weighted,sample,hh₀,hh₁,hh₂]
  change c.weighted _ _ _ _ = _
  calc
    _ = ({physicalParameters with cc:=c.cc,sc:=c.sc}:NodeParameters).weighted (physicalSample i) (x 0) (x 1) (x 2) :=
      congrArg (fun p : NodeParameters => p.weighted (physicalSample i) (x 0) (x 1) (x 2)) hparams
    _ = _ := (weighted_coefficients _ _ _ hc hs ..).trans (physical_weighted_node ..)

end SphericalLogEnergy.Sector
