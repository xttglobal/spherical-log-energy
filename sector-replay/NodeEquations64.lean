/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations0
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term133 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term132 A v) (v 19)
private theorem gate133 : checkedNodeGate 133 (.add 132 19) = true := by decide +kernel
theorem term133_correct (V : ℕ → ℝ) (h : NodeEquations V) : term133 realArithmetic V = V 133 := by
  rw [term133,term132_correct V h]
  exact (h 133 (.add 132 19) gate133).symm
def term134 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term133 A v) (term129 A v)
private theorem gate134 : checkedNodeGate 134 (.mul 133 129) = true := by decide +kernel
theorem term134_correct (V : ℕ → ℝ) (h : NodeEquations V) : term134 realArithmetic V = V 134 := by
  rw [term134,term133_correct V h,term129_correct V h]
  exact (h 134 (.mul 133 129) gate134).symm
def term135 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term134 A v) (v 18)
private theorem gate135 : checkedNodeGate 135 (.add 134 18) = true := by decide +kernel
theorem term135_correct (V : ℕ → ℝ) (h : NodeEquations V) : term135 realArithmetic V = V 135 := by
  rw [term135,term134_correct V h]
  exact (h 135 (.add 134 18) gate135).symm
def term136 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term135 A v) (term129 A v)
private theorem gate136 : checkedNodeGate 136 (.mul 135 129) = true := by decide +kernel
theorem term136_correct (V : ℕ → ℝ) (h : NodeEquations V) : term136 realArithmetic V = V 136 := by
  rw [term136,term135_correct V h,term129_correct V h]
  exact (h 136 (.mul 135 129) gate136).symm
def term137 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term136 A v) (v 17)
private theorem gate137 : checkedNodeGate 137 (.add 136 17) = true := by decide +kernel
theorem term137_correct (V : ℕ → ℝ) (h : NodeEquations V) : term137 realArithmetic V = V 137 := by
  rw [term137,term136_correct V h]
  exact (h 137 (.add 136 17) gate137).symm
def term138 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term137 A v) (term129 A v)
private theorem gate138 : checkedNodeGate 138 (.mul 137 129) = true := by decide +kernel
theorem term138_correct (V : ℕ → ℝ) (h : NodeEquations V) : term138 realArithmetic V = V 138 := by
  rw [term138,term137_correct V h,term129_correct V h]
  exact (h 138 (.mul 137 129) gate138).symm
def term139 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term138 A v) (v 16)
private theorem gate139 : checkedNodeGate 139 (.add 138 16) = true := by decide +kernel
theorem term139_correct (V : ℕ → ℝ) (h : NodeEquations V) : term139 realArithmetic V = V 139 := by
  rw [term139,term138_correct V h]
  exact (h 139 (.add 138 16) gate139).symm
def term140 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term139 A v) (term129 A v)
private theorem gate140 : checkedNodeGate 140 (.mul 139 129) = true := by decide +kernel
theorem term140_correct (V : ℕ → ℝ) (h : NodeEquations V) : term140 realArithmetic V = V 140 := by
  rw [term140,term139_correct V h,term129_correct V h]
  exact (h 140 (.mul 139 129) gate140).symm
def term141 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term140 A v) (v 15)
private theorem gate141 : checkedNodeGate 141 (.add 140 15) = true := by decide +kernel
theorem term141_correct (V : ℕ → ℝ) (h : NodeEquations V) : term141 realArithmetic V = V 141 := by
  rw [term141,term140_correct V h]
  exact (h 141 (.add 140 15) gate141).symm
def term142 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term141 A v) (term129 A v)
private theorem gate142 : checkedNodeGate 142 (.mul 141 129) = true := by decide +kernel
theorem term142_correct (V : ℕ → ℝ) (h : NodeEquations V) : term142 realArithmetic V = V 142 := by
  rw [term142,term141_correct V h,term129_correct V h]
  exact (h 142 (.mul 141 129) gate142).symm
def term143 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term142 A v) (v 14)
private theorem gate143 : checkedNodeGate 143 (.add 142 14) = true := by decide +kernel
theorem term143_correct (V : ℕ → ℝ) (h : NodeEquations V) : term143 realArithmetic V = V 143 := by
  rw [term143,term142_correct V h]
  exact (h 143 (.add 142 14) gate143).symm
def term144 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term143 A v) (term129 A v)
private theorem gate144 : checkedNodeGate 144 (.mul 143 129) = true := by decide +kernel
theorem term144_correct (V : ℕ → ℝ) (h : NodeEquations V) : term144 realArithmetic V = V 144 := by
  rw [term144,term143_correct V h,term129_correct V h]
  exact (h 144 (.mul 143 129) gate144).symm
def term145 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term144 A v) (v 13)
private theorem gate145 : checkedNodeGate 145 (.add 144 13) = true := by decide +kernel
theorem term145_correct (V : ℕ → ℝ) (h : NodeEquations V) : term145 realArithmetic V = V 145 := by
  rw [term145,term144_correct V h]
  exact (h 145 (.add 144 13) gate145).symm
def term146 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term145 A v) (term129 A v)
private theorem gate146 : checkedNodeGate 146 (.mul 145 129) = true := by decide +kernel
theorem term146_correct (V : ℕ → ℝ) (h : NodeEquations V) : term146 realArithmetic V = V 146 := by
  rw [term146,term145_correct V h,term129_correct V h]
  exact (h 146 (.mul 145 129) gate146).symm
def term147 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term146 A v) (v 12)
private theorem gate147 : checkedNodeGate 147 (.add 146 12) = true := by decide +kernel
theorem term147_correct (V : ℕ → ℝ) (h : NodeEquations V) : term147 realArithmetic V = V 147 := by
  rw [term147,term146_correct V h]
  exact (h 147 (.add 146 12) gate147).symm
def term148 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term147 A v) (term129 A v)
private theorem gate148 : checkedNodeGate 148 (.mul 147 129) = true := by decide +kernel
theorem term148_correct (V : ℕ → ℝ) (h : NodeEquations V) : term148 realArithmetic V = V 148 := by
  rw [term148,term147_correct V h,term129_correct V h]
  exact (h 148 (.mul 147 129) gate148).symm
def term149 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term148 A v) (v 11)
private theorem gate149 : checkedNodeGate 149 (.add 148 11) = true := by decide +kernel
theorem term149_correct (V : ℕ → ℝ) (h : NodeEquations V) : term149 realArithmetic V = V 149 := by
  rw [term149,term148_correct V h]
  exact (h 149 (.add 148 11) gate149).symm
def term150 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term149 A v) (term129 A v)
private theorem gate150 : checkedNodeGate 150 (.mul 149 129) = true := by decide +kernel
theorem term150_correct (V : ℕ → ℝ) (h : NodeEquations V) : term150 realArithmetic V = V 150 := by
  rw [term150,term149_correct V h,term129_correct V h]
  exact (h 150 (.mul 149 129) gate150).symm
def term151 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term150 A v) (v 10)
private theorem gate151 : checkedNodeGate 151 (.add 150 10) = true := by decide +kernel
theorem term151_correct (V : ℕ → ℝ) (h : NodeEquations V) : term151 realArithmetic V = V 151 := by
  rw [term151,term150_correct V h]
  exact (h 151 (.add 150 10) gate151).symm
def term152 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term151 A v) (term129 A v)
private theorem gate152 : checkedNodeGate 152 (.mul 151 129) = true := by decide +kernel
theorem term152_correct (V : ℕ → ℝ) (h : NodeEquations V) : term152 realArithmetic V = V 152 := by
  rw [term152,term151_correct V h,term129_correct V h]
  exact (h 152 (.mul 151 129) gate152).symm
def term153 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term152 A v) (v 9)
private theorem gate153 : checkedNodeGate 153 (.add 152 9) = true := by decide +kernel
theorem term153_correct (V : ℕ → ℝ) (h : NodeEquations V) : term153 realArithmetic V = V 153 := by
  rw [term153,term152_correct V h]
  exact (h 153 (.add 152 9) gate153).symm
def term154 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 12
private theorem gate154 : checkedNodeGate 154 (.constant (12:ℚ)) = true := by decide +kernel
theorem term154_correct (V : ℕ → ℝ) (h : NodeEquations V) : term154 realArithmetic V = V 154 := by
  rw [term154]
  have hh := h 154 (.constant (12:ℚ)) gate154
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term155 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 21) (term154 A v)
private theorem gate155 : checkedNodeGate 155 (.mul 21 154) = true := by decide +kernel
theorem term155_correct (V : ℕ → ℝ) (h : NodeEquations V) : term155 realArithmetic V = V 155 := by
  rw [term155,term154_correct V h]
  exact (h 155 (.mul 21 154) gate155).symm
def term156 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term155 A v) (term129 A v)
private theorem gate156 : checkedNodeGate 156 (.mul 155 129) = true := by decide +kernel
theorem term156_correct (V : ℕ → ℝ) (h : NodeEquations V) : term156 realArithmetic V = V 156 := by
  rw [term156,term155_correct V h,term129_correct V h]
  exact (h 156 (.mul 155 129) gate156).symm
def term157 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 11
private theorem gate157 : checkedNodeGate 157 (.constant (11:ℚ)) = true := by decide +kernel
theorem term157_correct (V : ℕ → ℝ) (h : NodeEquations V) : term157 realArithmetic V = V 157 := by
  rw [term157]
  have hh := h 157 (.constant (11:ℚ)) gate157
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term158 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 20) (term157 A v)
private theorem gate158 : checkedNodeGate 158 (.mul 20 157) = true := by decide +kernel
theorem term158_correct (V : ℕ → ℝ) (h : NodeEquations V) : term158 realArithmetic V = V 158 := by
  rw [term158,term157_correct V h]
  exact (h 158 (.mul 20 157) gate158).symm
def term159 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term156 A v) (term158 A v)
private theorem gate159 : checkedNodeGate 159 (.add 156 158) = true := by decide +kernel
theorem term159_correct (V : ℕ → ℝ) (h : NodeEquations V) : term159 realArithmetic V = V 159 := by
  rw [term159,term156_correct V h,term158_correct V h]
  exact (h 159 (.add 156 158) gate159).symm
def term160 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term159 A v) (term129 A v)
private theorem gate160 : checkedNodeGate 160 (.mul 159 129) = true := by decide +kernel
theorem term160_correct (V : ℕ → ℝ) (h : NodeEquations V) : term160 realArithmetic V = V 160 := by
  rw [term160,term159_correct V h,term129_correct V h]
  exact (h 160 (.mul 159 129) gate160).symm
def term161 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 10
private theorem gate161 : checkedNodeGate 161 (.constant (10:ℚ)) = true := by decide +kernel
theorem term161_correct (V : ℕ → ℝ) (h : NodeEquations V) : term161 realArithmetic V = V 161 := by
  rw [term161]
  have hh := h 161 (.constant (10:ℚ)) gate161
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term162 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 19) (term161 A v)
private theorem gate162 : checkedNodeGate 162 (.mul 19 161) = true := by decide +kernel
theorem term162_correct (V : ℕ → ℝ) (h : NodeEquations V) : term162 realArithmetic V = V 162 := by
  rw [term162,term161_correct V h]
  exact (h 162 (.mul 19 161) gate162).symm
def term163 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term160 A v) (term162 A v)
private theorem gate163 : checkedNodeGate 163 (.add 160 162) = true := by decide +kernel
theorem term163_correct (V : ℕ → ℝ) (h : NodeEquations V) : term163 realArithmetic V = V 163 := by
  rw [term163,term160_correct V h,term162_correct V h]
  exact (h 163 (.add 160 162) gate163).symm
def term164 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term163 A v) (term129 A v)
private theorem gate164 : checkedNodeGate 164 (.mul 163 129) = true := by decide +kernel
theorem term164_correct (V : ℕ → ℝ) (h : NodeEquations V) : term164 realArithmetic V = V 164 := by
  rw [term164,term163_correct V h,term129_correct V h]
  exact (h 164 (.mul 163 129) gate164).symm
def term165 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 9
private theorem gate165 : checkedNodeGate 165 (.constant (9:ℚ)) = true := by decide +kernel
theorem term165_correct (V : ℕ → ℝ) (h : NodeEquations V) : term165 realArithmetic V = V 165 := by
  rw [term165]
  have hh := h 165 (.constant (9:ℚ)) gate165
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term166 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 18) (term165 A v)
private theorem gate166 : checkedNodeGate 166 (.mul 18 165) = true := by decide +kernel
theorem term166_correct (V : ℕ → ℝ) (h : NodeEquations V) : term166 realArithmetic V = V 166 := by
  rw [term166,term165_correct V h]
  exact (h 166 (.mul 18 165) gate166).symm
def term167 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term164 A v) (term166 A v)
private theorem gate167 : checkedNodeGate 167 (.add 164 166) = true := by decide +kernel
theorem term167_correct (V : ℕ → ℝ) (h : NodeEquations V) : term167 realArithmetic V = V 167 := by
  rw [term167,term164_correct V h,term166_correct V h]
  exact (h 167 (.add 164 166) gate167).symm
def term168 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term167 A v) (term129 A v)
private theorem gate168 : checkedNodeGate 168 (.mul 167 129) = true := by decide +kernel
theorem term168_correct (V : ℕ → ℝ) (h : NodeEquations V) : term168 realArithmetic V = V 168 := by
  rw [term168,term167_correct V h,term129_correct V h]
  exact (h 168 (.mul 167 129) gate168).symm
def term169 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 8
private theorem gate169 : checkedNodeGate 169 (.constant (8:ℚ)) = true := by decide +kernel
theorem term169_correct (V : ℕ → ℝ) (h : NodeEquations V) : term169 realArithmetic V = V 169 := by
  rw [term169]
  have hh := h 169 (.constant (8:ℚ)) gate169
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term170 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 17) (term169 A v)
private theorem gate170 : checkedNodeGate 170 (.mul 17 169) = true := by decide +kernel
theorem term170_correct (V : ℕ → ℝ) (h : NodeEquations V) : term170 realArithmetic V = V 170 := by
  rw [term170,term169_correct V h]
  exact (h 170 (.mul 17 169) gate170).symm
def term171 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term168 A v) (term170 A v)
private theorem gate171 : checkedNodeGate 171 (.add 168 170) = true := by decide +kernel
theorem term171_correct (V : ℕ → ℝ) (h : NodeEquations V) : term171 realArithmetic V = V 171 := by
  rw [term171,term168_correct V h,term170_correct V h]
  exact (h 171 (.add 168 170) gate171).symm
def term172 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term171 A v) (term129 A v)
private theorem gate172 : checkedNodeGate 172 (.mul 171 129) = true := by decide +kernel
theorem term172_correct (V : ℕ → ℝ) (h : NodeEquations V) : term172 realArithmetic V = V 172 := by
  rw [term172,term171_correct V h,term129_correct V h]
  exact (h 172 (.mul 171 129) gate172).symm
def term173 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 7
private theorem gate173 : checkedNodeGate 173 (.constant (7:ℚ)) = true := by decide +kernel
theorem term173_correct (V : ℕ → ℝ) (h : NodeEquations V) : term173 realArithmetic V = V 173 := by
  rw [term173]
  have hh := h 173 (.constant (7:ℚ)) gate173
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term174 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 16) (term173 A v)
private theorem gate174 : checkedNodeGate 174 (.mul 16 173) = true := by decide +kernel
theorem term174_correct (V : ℕ → ℝ) (h : NodeEquations V) : term174 realArithmetic V = V 174 := by
  rw [term174,term173_correct V h]
  exact (h 174 (.mul 16 173) gate174).symm
def term175 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term172 A v) (term174 A v)
private theorem gate175 : checkedNodeGate 175 (.add 172 174) = true := by decide +kernel
theorem term175_correct (V : ℕ → ℝ) (h : NodeEquations V) : term175 realArithmetic V = V 175 := by
  rw [term175,term172_correct V h,term174_correct V h]
  exact (h 175 (.add 172 174) gate175).symm
def term176 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term175 A v) (term129 A v)
private theorem gate176 : checkedNodeGate 176 (.mul 175 129) = true := by decide +kernel
theorem term176_correct (V : ℕ → ℝ) (h : NodeEquations V) : term176 realArithmetic V = V 176 := by
  rw [term176,term175_correct V h,term129_correct V h]
  exact (h 176 (.mul 175 129) gate176).symm
def term177 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 6
private theorem gate177 : checkedNodeGate 177 (.constant (6:ℚ)) = true := by decide +kernel
theorem term177_correct (V : ℕ → ℝ) (h : NodeEquations V) : term177 realArithmetic V = V 177 := by
  rw [term177]
  have hh := h 177 (.constant (6:ℚ)) gate177
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term178 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 15) (term177 A v)
private theorem gate178 : checkedNodeGate 178 (.mul 15 177) = true := by decide +kernel
theorem term178_correct (V : ℕ → ℝ) (h : NodeEquations V) : term178 realArithmetic V = V 178 := by
  rw [term178,term177_correct V h]
  exact (h 178 (.mul 15 177) gate178).symm
def term179 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term176 A v) (term178 A v)
private theorem gate179 : checkedNodeGate 179 (.add 176 178) = true := by decide +kernel
theorem term179_correct (V : ℕ → ℝ) (h : NodeEquations V) : term179 realArithmetic V = V 179 := by
  rw [term179,term176_correct V h,term178_correct V h]
  exact (h 179 (.add 176 178) gate179).symm
def term180 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term179 A v) (term129 A v)
private theorem gate180 : checkedNodeGate 180 (.mul 179 129) = true := by decide +kernel
theorem term180_correct (V : ℕ → ℝ) (h : NodeEquations V) : term180 realArithmetic V = V 180 := by
  rw [term180,term179_correct V h,term129_correct V h]
  exact (h 180 (.mul 179 129) gate180).symm
def term181 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 5
private theorem gate181 : checkedNodeGate 181 (.constant (5:ℚ)) = true := by decide +kernel
theorem term181_correct (V : ℕ → ℝ) (h : NodeEquations V) : term181 realArithmetic V = V 181 := by
  rw [term181]
  have hh := h 181 (.constant (5:ℚ)) gate181
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term182 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 14) (term181 A v)
private theorem gate182 : checkedNodeGate 182 (.mul 14 181) = true := by decide +kernel
theorem term182_correct (V : ℕ → ℝ) (h : NodeEquations V) : term182 realArithmetic V = V 182 := by
  rw [term182,term181_correct V h]
  exact (h 182 (.mul 14 181) gate182).symm
def term183 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term180 A v) (term182 A v)
private theorem gate183 : checkedNodeGate 183 (.add 180 182) = true := by decide +kernel
theorem term183_correct (V : ℕ → ℝ) (h : NodeEquations V) : term183 realArithmetic V = V 183 := by
  rw [term183,term180_correct V h,term182_correct V h]
  exact (h 183 (.add 180 182) gate183).symm
def term184 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term183 A v) (term129 A v)
private theorem gate184 : checkedNodeGate 184 (.mul 183 129) = true := by decide +kernel
theorem term184_correct (V : ℕ → ℝ) (h : NodeEquations V) : term184 realArithmetic V = V 184 := by
  rw [term184,term183_correct V h,term129_correct V h]
  exact (h 184 (.mul 183 129) gate184).symm
def term185 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 4
private theorem gate185 : checkedNodeGate 185 (.constant (4:ℚ)) = true := by decide +kernel
theorem term185_correct (V : ℕ → ℝ) (h : NodeEquations V) : term185 realArithmetic V = V 185 := by
  rw [term185]
  have hh := h 185 (.constant (4:ℚ)) gate185
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term186 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 13) (term185 A v)
private theorem gate186 : checkedNodeGate 186 (.mul 13 185) = true := by decide +kernel
theorem term186_correct (V : ℕ → ℝ) (h : NodeEquations V) : term186 realArithmetic V = V 186 := by
  rw [term186,term185_correct V h]
  exact (h 186 (.mul 13 185) gate186).symm
def term187 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term184 A v) (term186 A v)
private theorem gate187 : checkedNodeGate 187 (.add 184 186) = true := by decide +kernel
theorem term187_correct (V : ℕ → ℝ) (h : NodeEquations V) : term187 realArithmetic V = V 187 := by
  rw [term187,term184_correct V h,term186_correct V h]
  exact (h 187 (.add 184 186) gate187).symm
def term188 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term187 A v) (term129 A v)
private theorem gate188 : checkedNodeGate 188 (.mul 187 129) = true := by decide +kernel
theorem term188_correct (V : ℕ → ℝ) (h : NodeEquations V) : term188 realArithmetic V = V 188 := by
  rw [term188,term187_correct V h,term129_correct V h]
  exact (h 188 (.mul 187 129) gate188).symm
def term189 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 3
private theorem gate189 : checkedNodeGate 189 (.constant (3:ℚ)) = true := by decide +kernel
theorem term189_correct (V : ℕ → ℝ) (h : NodeEquations V) : term189 realArithmetic V = V 189 := by
  rw [term189]
  have hh := h 189 (.constant (3:ℚ)) gate189
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term190 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 12) (term189 A v)
private theorem gate190 : checkedNodeGate 190 (.mul 12 189) = true := by decide +kernel
theorem term190_correct (V : ℕ → ℝ) (h : NodeEquations V) : term190 realArithmetic V = V 190 := by
  rw [term190,term189_correct V h]
  exact (h 190 (.mul 12 189) gate190).symm
def term191 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term188 A v) (term190 A v)
private theorem gate191 : checkedNodeGate 191 (.add 188 190) = true := by decide +kernel
theorem term191_correct (V : ℕ → ℝ) (h : NodeEquations V) : term191 realArithmetic V = V 191 := by
  rw [term191,term188_correct V h,term190_correct V h]
  exact (h 191 (.add 188 190) gate191).symm
def term192 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term191 A v) (term129 A v)
private theorem gate192 : checkedNodeGate 192 (.mul 191 129) = true := by decide +kernel
theorem term192_correct (V : ℕ → ℝ) (h : NodeEquations V) : term192 realArithmetic V = V 192 := by
  rw [term192,term191_correct V h,term129_correct V h]
  exact (h 192 (.mul 191 129) gate192).symm
def term193 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 11) (term126 A v)
private theorem gate193 : checkedNodeGate 193 (.mul 11 126) = true := by decide +kernel
theorem term193_correct (V : ℕ → ℝ) (h : NodeEquations V) : term193 realArithmetic V = V 193 := by
  rw [term193,term126_correct V h]
  exact (h 193 (.mul 11 126) gate193).symm
def term194 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term192 A v) (term193 A v)
private theorem gate194 : checkedNodeGate 194 (.add 192 193) = true := by decide +kernel
theorem term194_correct (V : ℕ → ℝ) (h : NodeEquations V) : term194 realArithmetic V = V 194 := by
  rw [term194,term192_correct V h,term193_correct V h]
  exact (h 194 (.add 192 193) gate194).symm
def term195 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term194 A v) (term129 A v)
private theorem gate195 : checkedNodeGate 195 (.mul 194 129) = true := by decide +kernel
theorem term195_correct (V : ℕ → ℝ) (h : NodeEquations V) : term195 realArithmetic V = V 195 := by
  rw [term195,term194_correct V h,term129_correct V h]
  exact (h 195 (.mul 194 129) gate195).symm
def term196 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 10) (term95 A v)
private theorem gate196 : checkedNodeGate 196 (.mul 10 95) = true := by decide +kernel
theorem term196_correct (V : ℕ → ℝ) (h : NodeEquations V) : term196 realArithmetic V = V 196 := by
  rw [term196,term95_correct V h]
  exact (h 196 (.mul 10 95) gate196).symm
end Smale7.C07
