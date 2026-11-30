/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

noncomputable section
open Finset SimpleGraph
namespace SphericalLogEnergy

/-- When a new supporting plane clips a connected set of vertices of a simple
three-dimensional polytope, it crosses at most two more edges than it removes
vertices. Boundary edges are counted at their unique endpoint in the cut. -/
theorem connected_cubic_cut_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hc : (G.induce (↑S:Set V)).Connected)
    (hd : ∀ x ∈ S, G.degree x ≤ 3) :
    (∑ v : S, (G.neighborFinset (v:V) \ S).card) ≤ S.card+2 := by
  classical
  let H := G.induce (↑S:Set V)
  have h (v : S) : (G.neighborFinset (v:V) \ S).card + H.degree v = G.degree v := by
    let e : (H.neighborFinset v) ≃ ↥(G.neighborFinset v.val ∩ S) := {
      toFun := fun w => ⟨w.val.val, mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((H.mem_neighborFinset ..).mp w.property), w.val.property⟩⟩
      invFun := fun w => ⟨⟨w.val,(mem_inter.mp w.property).2⟩,(H.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp (mem_inter.mp w.property).1)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    have ee : (H.neighborFinset v).card = (G.neighborFinset v.val ∩ S).card :=
      by simpa only [Fintype.card_coe] using Fintype.card_congr e
    change _ + (H.neighborFinset v).card = _
    rw [ee]
    exact card_sdiff_add_card_inter _ _
  have hs : (∑ v : S, (G.neighborFinset (v:V) \ S).card) + ∑ v : S, H.degree v ≤ 3*S.card := by
    rw [←sum_add_distrib]
    calc
      _ ≤ ∑ _v : S, 3 := sum_le_sum fun v _ => (h v).trans_le (hd _ v.property)
      _ = _ := by simp [mul_comm]
  have he : S.card ≤ H.edgeFinset.card+1 := by
    have hh : Nat.card (↥S) ≤ Nat.card H.edgeSet+1 := hc.card_vert_le_card_edgeSet_add_one
    simpa [H.edgeFinset_card,Nat.card_eq_fintype_card] using hh
  have heq : (∑ v : S, H.degree v)=2*H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  rw [heq] at hs
  omega

end SphericalLogEnergy
