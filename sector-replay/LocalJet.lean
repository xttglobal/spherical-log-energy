/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.ArchivedLeafCertificate
import SectorCover

namespace SectorJet
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine

/-- This rational box contains the four local leaves and the reference point.
Its rational midpoint lets the archived third-derivative theorem apply directly. -/
def localLeaf : NumericLeaf :=
  ⟨0,"L",![0.5372,0,0.5232],![0.5374,0.0003,0.5239],
    ![0.5373,0.00015,0.52355],![0.0001,0.00015,0.00035]⟩

theorem localLeaf_contains (x : Parameters3)
    (h : SphericalLogEnergy.Sector.localBox.Contains (x 0) (x 1) (x 2)) :
    LeafContains localLeaf x := by
  rcases h with ⟨ha,hb,hc,hd,he,hf⟩
  intro i
  fin_cases i
  · exact ⟨ha,hb⟩
  · exact ⟨hc,hd⟩
  · exact ⟨he,hf⟩

theorem localGeometry : leafGeometryCheck localLeaf = true := by decide +kernel

/-- Half a millionth of slack in each entry is reserved for analytic transfer. -/
def localBoundsPass (I : Smale7.Symmetric3 IntervalDyadic) : Bool :=
  decide (1.1476005 ≤ I.xx.lo.toRat ∧ 0.0101205 ≤ I.yy.lo.toRat ∧ 0.0109705 ≤ I.zz.lo.toRat ∧
    intervalDeviation I.xy 0 ≤ 0.0028095 ∧ intervalDeviation I.xz 0 ≤ 0.0599995 ∧
    intervalDeviation I.yz 0 ≤ 0.0012895)

structure LocalFiniteBounds (H : Smale7.Symmetric3 ℝ) : Prop where
  xx : ((1.1476005 : ℚ) : ℝ) ≤ H.xx
  yy : ((0.0101205 : ℚ) : ℝ) ≤ H.yy
  zz : ((0.0109705 : ℚ) : ℝ) ≤ H.zz
  xy : |H.xy| ≤ ((0.0028095 : ℚ) : ℝ)
  xz : |H.xz| ≤ ((0.0599995 : ℚ) : ℝ)
  yz : |H.yz| ≤ ((0.0012895 : ℚ) : ℝ)

theorem localBounds_of_pass {I : Smale7.Symmetric3 IntervalDyadic} {H : Smale7.Symmetric3 ℝ}
    (h : localBoundsPass I = true) (he : H.Enclosed I) : LocalFiniteBounds H := by
  obtain ⟨xx,yy,zz,xy,xz,yz⟩ := of_decide_eq_true h
  obtain ⟨hx,hy,hz,hxy,hxz,hyz⟩ := he
  have off (x : ℝ) (i : IntervalDyadic) (a : ℚ) (hm : x ∈ i) (ha : intervalDeviation i 0 ≤ a) :
      |x| ≤ (a:ℝ) := by
    simpa using (intervalDeviation_sound i 0 x hm).trans (Rat.cast_le.mpr ha)
  exact ⟨(Rat.cast_le.mpr xx).trans hx.1, (Rat.cast_le.mpr yy).trans hy.1,
    (Rat.cast_le.mpr zz).trans hz.1, off _ _ _ hxy xy, off _ _ _ hxz xz, off _ _ _ hyz yz⟩

theorem localHessian_of_jets (constants : ℕ → ℝ)
    (hconstants : envMemDyadic constants (arrayEnv constantInputs))
    (x : Parameters3) (hx : SphericalLogEnergy.Sector.localBox.Contains (x 0) (x 1) (x 2))
    (hessian : Fin 6 → Array IntervalDyadic) (third : Fin 10 → Array IntervalDyadic)
    (hH : ∀ k, sampleJet canonicalPrograms (leafInput localLeaf true) hessianPairs[k.val]! = .ok (hessian k))
    (ht : ∀ k, sampleJet canonicalPrograms (leafInput localLeaf false) thirdTriples[k.val]! = .ok (third k))
    (hp : localBoundsPass (sampledTaylorHessian localLeaf hessian third) = true) :
    LocalFiniteBounds (programHessian3 sectorExpressionProgram sectorInputCount sectorOutput
      (sectorEnv constants x) 0) := by
  obtain ⟨hc,_,hr⟩ := leafGeometryCheck_sound localLeaf localGeometry
  exact localBounds_of_pass hp (sampledTaylorHessian_enclosed localLeaf constants hconstants x hc
    (localLeaf_contains x hx) hr hessian third hH ht)

end SectorJet
