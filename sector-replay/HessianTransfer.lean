/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LocalJet
import LocalHessian

namespace SectorJet

open SphericalLogEnergy.Sector

/-- Apply the reserved entrywise error after a finite physical Hessian has
been certified on the local boxes. -/
theorem referenceBounds_of_localFiniteBounds {F : Smale7.Symmetric3 ℝ}
    {H : SphericalLogEnergy.Sector.Symmetric3 ℝ} (hf : LocalFiniteBounds F)
    (hxx : |H.xx-F.xx| ≤ 0.0000005) (hyy : |H.yy-F.yy| ≤ 0.0000005)
    (hzz : |H.zz-F.zz| ≤ 0.0000005) (hxy : |H.xy-F.xy| ≤ 0.0000005)
    (hxz : |H.xz-F.xz| ≤ 0.0000005) (hyz : |H.yz-F.yz| ≤ 0.0000005) :
    ReferenceHessianBounds H := by
  obtain ⟨xx,yy,zz,xy,xz,yz⟩ := hf
  norm_num at xx yy zz xy xz yz
  have perturb {x y a : ℝ} (he : |x-y| ≤ 0.0000005) (hy : |y| ≤ a) :
      |x| ≤ 0.0000005+a := by
    simpa only [sub_add_cancel] using (abs_add_le (x-y) y).trans (add_le_add he hy)
  constructor
  · linarith only [(abs_le.mp hxx).1,xx]
  · linarith only [(abs_le.mp hyy).1,yy]
  · linarith only [(abs_le.mp hzz).1,zz]
  · linarith only [perturb hxy xy]
  · linarith only [perturb hxz xz]
  · linarith only [perturb hyz yz]

end SectorJet
