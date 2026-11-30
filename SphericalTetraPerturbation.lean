/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SphericalExposedStability
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

noncomputable section
open Set Finset Filter Real Metric
open scoped Classical Topology InnerProductSpace Matrix
namespace SphericalLogEnergy

/-- Arbitrarily small perturbations of the four selected coordinates give
three spanning difference vectors. A characteristic polynomial excludes
only finitely many perturbation sizes, and all strict physical pairs persist. -/
theorem expose_with_spanning_tetra {ι : Type*} [Fintype ι] (X : ι → Space) (B : Fin 4 ↪ ι) :
    ∃ Y : ι → Space, (∀ i j, strictExposedPair X i j → strictExposedPair Y i j) ∧
      ∀ v : Space, (∀ i : Fin 3, ⟪Y (B i.succ)-Y (B 0),v⟫_ℝ=0) → v=0 := by
  classical
  let W (k : ι) : Space := ∑ i : Fin 3, if k=B i.succ then EuclideanSpace.single i (1:ℝ) else 0
  have w₀ : W (B 0)=0 := by simp [W,B.injective.eq_iff,Ne.symm (Fin.succ_ne_zero _)]
  have wj (j : Fin 3) : W (B j.succ)=EuclideanSpace.single j (1:ℝ) := by
    simp [W,B.injective.eq_iff,Fin.succ_inj]
  let Y (t : ℝ) (i : ι) := X i+t • W i
  have hc : Continuous Y := continuous_pi fun i => continuous_const.add (continuous_id.smul continuous_const)
  have hy : Tendsto Y (𝓝[>] 0) (𝓝 X) := by
    have h0 : Y 0=X := by funext i; simp [Y]
    exact h0 ▸ (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (X (B i.succ)-X (B 0)) j
  let P := (-M).charpoly
  let T := P.roots.toFinset.erase 0
  have hn : (0:ℝ) ∉ T := notMem_erase _ _
  have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∉ T := mem_nhdsWithin_of_mem_nhds (T.finite_toSet.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨t,ht,h₁,h₂⟩ := (hne.and ((hy.eventually (configuration_pairs_stable X)).and (self_mem_nhdsWithin (s := Ioi (0:ℝ))))).exists
  have hp : P.eval t≠0 := by
    intro h
    apply ht
    exact mem_erase.mpr ⟨(show 0<t from h₂).ne',Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (-M).charpoly_monic.ne_zero).mpr h)⟩
  let D := Matrix.scalar (Fin 3) t+M
  have hdet : D.det≠0 := by simpa only [P,Matrix.eval_charpoly,sub_neg_eq_add,D] using hp
  refine ⟨Y t,h₁,?_⟩
  intro v h
  by_contra hn
  let a : Fin 3 → ℝ := fun j => v j
  have ha : a≠0 := fun h => hn (by ext j; exact congrFun h j)
  apply hdet (Matrix.exists_mulVec_eq_zero_iff.mp ?_)
  refine ⟨a,ha,?_⟩
  funext i
  have hd : Y t (B i.succ)-Y t (B 0)=(X (B i.succ)-X (B 0))+t • EuclideanSpace.single i (1:ℝ) := by
    simp [Y,wj,w₀,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  have eq := h i
  rw [hd,inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left] at eq
  simp only [map_one,one_mul] at eq
  change ((Matrix.scalar (Fin 3) t+M) *ᵥ a) i=0
  rw [Matrix.add_mulVec,Pi.add_apply]
  have hsc : (Matrix.scalar (Fin 3) t *ᵥ a) i=t*a i := by
    simp [Matrix.mulVec,dotProduct,Matrix.scalar_apply,Matrix.diagonal_apply,ite_mul]
  rw [hsc]
  rw [PiLp.inner_apply] at eq
  have hinner (a b : ℝ) : ⟪a,b⟫_ℝ=b*a := rfl
  simpa only [hinner,Matrix.mulVec,dotProduct,M,a,mul_comm,add_comm] using eq

end SphericalLogEnergy
