/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PolyhedralVertexDegree
import Mathlib.Data.Finset.Option

noncomputable section
open Set Finset Module
open scoped Classical
namespace SphericalLogEnergy

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

def appendPlane (A : ι → E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ) : Option ι → E →ₗ[ℝ] ℝ := fun i => i.elim g A
def appendOffset (b : ι → ℝ) (t : ℝ) : Option ι → ℝ := fun i => i.elim t b

theorem activePlanes_append (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) (g : E →ₗ[ℝ] ℝ) (t : ℝ) (x : E) :
    activePlanes (appendPlane A g) (appendOffset b t) x =
      if g x=t then insert none ((activePlanes A b x).map Function.Embedding.some) else
        (activePlanes A b x).map Function.Embedding.some := by
  ext i
  cases i <;> by_cases h : g x=t <;> simp [h,appendPlane,appendOffset]

theorem two_contact_ray_vertex {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} (hE : finrank ℝ E=3)
    (hI : independentContacts A b) (hB : Bornology.IsBounded (halfspaceBody A b))
    {x v : E} (hx : x ∈ halfspaceBody A b) (hS : (activePlanes A b x).card=2)
    (hv : v≠0) (horth : ∀ i ∈ activePlanes A b x, A i v=0) :
    ∃ (y : supportVertices A b) (u : ℝ), 0<u ∧ (y:E)=x+u • v ∧
      activePlanes A b x ⊆ activePlanes A b (y:E) := by
  obtain ⟨u,hu,hnew,⟨j,hj,hja⟩,hkeep⟩ := halfspace_ray_exit hB hx hv
    (fun i hi => (horth i (mem_activePlanes.mpr hi)).le)
  let S := activePlanes A b x
  let T := activePlanes A b (x+u • v)
  have hinc : S ⊆ T := fun i hi => mem_activePlanes.mpr (hkeep i (mem_activePlanes.mp hi) (horth i hi))
  have hjn : j ∉ S := fun hj' => hj.ne' (horth _ hj')
  have hcard : T.card=3 := by
    have hl := card_le_card (insert_subset (mem_activePlanes.mpr hja) hinc)
    rw [card_insert_of_notMem hjn,hS] at hl
    have hb := (hI _ hnew).fintype_card_le_finrank
    rw [Fintype.card_coe,Subspace.dual_finrank_eq,hE] at hb
    exact le_antisymm hb hl
  exact ⟨⟨x+u • v,hnew,hcard⟩,u,hu,rfl,hinc⟩

/-- Each newly created vertex is the unique intersection of the new support
plane with an old graph edge joining the removed and the retained vertices. -/
theorem new_vertex_on_crossing {A : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} (g : E →ₗ[ℝ] ℝ) (t : ℝ)
    (hE : finrank ℝ E=3) (hI : independentContacts A b) (hB : Bornology.IsBounded (halfspaceBody A b))
    (hNew : independentContacts (appendPlane A g) (appendOffset b t))
    (x : supportVertices (appendPlane A g) (appendOffset b t)) (hcut : g x=t) :
    ∃ y z : supportVertices A b, (supportGraph A b).Adj y z ∧ t<g y ∧ g z<t ∧
      ∃ c ∈ Ioo (0:ℝ) 1, (x:E)=(1-c) • (y:E)+c • (z:E) := by
  let S := activePlanes A b (x:E)
  let T := activePlanes (appendPlane A g) (appendOffset b t) (x:E)
  let C := activeCoordinates hE hNew x
  have hnone : none ∈ T := mem_activePlanes.mpr hcut
  let k : T := ⟨none,hnone⟩
  let v : E := C.symm (Pi.single k 1)
  have he (j : T) : appendPlane A g j v = if j=k then 1 else 0 := by
    rw [←activeCoordinates_apply hE hNew x]
    change C (C.symm _) j=_
    simp [Pi.single_apply,eq_comm]
  have hgv : g v=1 := by simpa [k,appendPlane] using he k
  have hv : v≠0 := by intro h0; simp [h0] at hgv
  have horth (i : ι) (hi : i ∈ S) : A i v=0 := by
    have hai : A i x=b i := mem_activePlanes.mp hi
    let j : T := ⟨some i,mem_activePlanes.mpr (show appendPlane A g (some i) x=appendOffset b t (some i) from hai)⟩
    have hne : j≠k := fun h => Option.some_ne_none _ (congrArg Subtype.val h)
    exact (he j).trans (if_neg hne)
  have hScard : S.card=2 := by
    have hcard := x.property.2
    rw [activePlanes_append,if_pos hcut,card_insert_of_notMem (by simp),card_map] at hcard
    change S.card + 1=3 at hcard
    omega
  have hx : (x:E) ∈ halfspaceBody A b := fun i => x.property.1 (some i)
  obtain ⟨y,u,hu,hy,hyk⟩ := two_contact_ray_vertex hE hI hB hx hScard hv horth
  obtain ⟨z,w,hw,hz,hzk⟩ := two_contact_ray_vertex hE hI hB hx hScard (neg_ne_zero.mpr hv) (fun i hi => by rw [map_neg,horth i hi,neg_zero])
  have hyg : t<g y := by rw [hy,map_add,map_smul,hcut,hgv,smul_eq_mul,mul_one]; linarith
  have hzg : g z<t := by rw [hz,map_add,map_smul,map_neg,hcut,hgv,smul_eq_mul]; linarith
  have hinc : S ⊆ activePlanes A b (y:E) ∩ activePlanes A b (z:E) := fun i hi => mem_inter.mpr ⟨hyk hi,hzk hi⟩
  have hsum := add_pos hu hw
  refine ⟨y,z,⟨fun h => hyg.not_ge (h ▸ hzg.le),hScard ▸ card_le_card hinc⟩,hyg,hzg,u/(u+w),
    ⟨div_pos hu hsum,(div_lt_one hsum).mpr (by linarith)⟩,?_⟩
  rw [hy,hz,smul_add,smul_add,smul_smul,smul_smul,smul_neg]
  match_scalars
  <;> field_simp [hsum.ne']
  <;> ring

theorem crossing_determines_cut {g : E →ₗ[ℝ] ℝ} {t : ℝ} {y z x x' : E}
    (hy : t<g y) (hz : g z<t) (h : g x=t) (h' : g x'=t)
    (he : ∃ c : ℝ, x=(1-c) • y+c • z) (he' : ∃ c : ℝ, x'=(1-c) • y+c • z) : x=x' := by
  obtain ⟨c,rfl⟩ := he
  obtain ⟨c',rfl⟩ := he'
  simp only [map_add,map_smul,smul_eq_mul] at h h'
  have hmul : (c-c')*(g y-g z)=0 := by linear_combination h'-h
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hz.trans hy).ne'))
  rw [he]

end SphericalLogEnergy
