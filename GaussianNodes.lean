/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussBrackets

noncomputable section
namespace SphericalLogEnergy.Gauss
open Polynomial Finset Set

def root (i : Fin 96) : ℝ := (root_exists _ (all_nodes_enclosed i)).choose

theorem root_spec (i : Fin 96) : root i ∈ Icc (shiftedLo data[i.val]!) (shiftedHi data[i.val]!) ∧
    legendre.eval (root i) = 0 := (root_exists _ (all_nodes_enclosed i)).choose_spec

def node (i : Fin 96) : ℝ := 2*root i-1

theorem node_mem (i : Fin 96) :
    (data[i.val]!.nodeLo:ℝ) ≤ node i ∧ node i ≤ data[i.val]!.nodeHi := by
  have h := all_nodes_enclosed i
  obtain ⟨_, hlo, hhi, _, _⟩ := of_decide_eq_true h
  have hlo' := (Rat.cast_le (K := ℝ)).mpr hlo
  have hhi' := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hlo' hhi'
  rw [mul_div_assoc] at hlo' hhi'
  unfold node
  obtain ⟨⟨hr,hr'⟩,_⟩ := root_spec i
  unfold shiftedLo at hr
  unfold shiftedHi at hr'
  constructor <;> linarith


theorem root_strictAnti : StrictAnti root := by
  intro i j hij
  have h : (data[j.val]!.nodeHi:ℝ) < data[i.val]!.nodeLo := by
    exact_mod_cast node_brackets_disjoint i j hij
  have hx := lt_of_le_of_lt (node_mem j).2 (h.trans_le (node_mem i).1)
  unfold node at hx
  linarith

end SphericalLogEnergy.Gauss
