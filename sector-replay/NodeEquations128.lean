/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations64
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term197 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term195 A v) (term196 A v)
private theorem gate197 : checkedNodeGate 197 (.add 195 196) = true := by decide +kernel
theorem term197_correct (V : ℕ → ℝ) (h : NodeEquations V) : term197 realArithmetic V = V 197 := by
  rw [term197,term195_correct V h,term196_correct V h]
  exact (h 197 (.add 195 196) gate197).symm
def term198 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term153 A v) (term153 A v)
private theorem gate198 : checkedNodeGate 198 (.mul 153 153) = true := by decide +kernel
theorem term198_correct (V : ℕ → ℝ) (h : NodeEquations V) : term198 realArithmetic V = V 198 := by
  rw [term198,term153_correct V h]
  exact (h 198 (.mul 153 153) gate198).symm
def term199 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term95 A v) (term198 A v)
private theorem gate199 : checkedNodeGate 199 (.mul 95 198) = true := by decide +kernel
theorem term199_correct (V : ℕ → ℝ) (h : NodeEquations V) : term199 realArithmetic V = V 199 := by
  rw [term199,term95_correct V h,term198_correct V h]
  exact (h 199 (.mul 95 198) gate199).symm
def term200 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 30) (term199 A v)
private theorem gate200 : checkedNodeGate 200 (.mul 30 199) = true := by decide +kernel
theorem term200_correct (V : ℕ → ℝ) (h : NodeEquations V) : term200 realArithmetic V = V 200 := by
  rw [term200,term199_correct V h]
  exact (h 200 (.mul 30 199) gate200).symm
def term201 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term200 A v) (v 29)
private theorem gate201 : checkedNodeGate 201 (.add 200 29) = true := by decide +kernel
theorem term201_correct (V : ℕ → ℝ) (h : NodeEquations V) : term201 realArithmetic V = V 201 := by
  rw [term201,term200_correct V h]
  exact (h 201 (.add 200 29) gate201).symm
def term202 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term201 A v) (term199 A v)
private theorem gate202 : checkedNodeGate 202 (.mul 201 199) = true := by decide +kernel
theorem term202_correct (V : ℕ → ℝ) (h : NodeEquations V) : term202 realArithmetic V = V 202 := by
  rw [term202,term201_correct V h,term199_correct V h]
  exact (h 202 (.mul 201 199) gate202).symm
def term203 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term202 A v) (v 28)
private theorem gate203 : checkedNodeGate 203 (.add 202 28) = true := by decide +kernel
theorem term203_correct (V : ℕ → ℝ) (h : NodeEquations V) : term203 realArithmetic V = V 203 := by
  rw [term203,term202_correct V h]
  exact (h 203 (.add 202 28) gate203).symm
def term204 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term203 A v) (term199 A v)
private theorem gate204 : checkedNodeGate 204 (.mul 203 199) = true := by decide +kernel
theorem term204_correct (V : ℕ → ℝ) (h : NodeEquations V) : term204 realArithmetic V = V 204 := by
  rw [term204,term203_correct V h,term199_correct V h]
  exact (h 204 (.mul 203 199) gate204).symm
def term205 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term204 A v) (v 27)
private theorem gate205 : checkedNodeGate 205 (.add 204 27) = true := by decide +kernel
theorem term205_correct (V : ℕ → ℝ) (h : NodeEquations V) : term205 realArithmetic V = V 205 := by
  rw [term205,term204_correct V h]
  exact (h 205 (.add 204 27) gate205).symm
def term206 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term205 A v) (term199 A v)
private theorem gate206 : checkedNodeGate 206 (.mul 205 199) = true := by decide +kernel
theorem term206_correct (V : ℕ → ℝ) (h : NodeEquations V) : term206 realArithmetic V = V 206 := by
  rw [term206,term205_correct V h,term199_correct V h]
  exact (h 206 (.mul 205 199) gate206).symm
def term207 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term206 A v) (v 26)
private theorem gate207 : checkedNodeGate 207 (.add 206 26) = true := by decide +kernel
theorem term207_correct (V : ℕ → ℝ) (h : NodeEquations V) : term207 realArithmetic V = V 207 := by
  rw [term207,term206_correct V h]
  exact (h 207 (.add 206 26) gate207).symm
def term208 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term207 A v) (term199 A v)
private theorem gate208 : checkedNodeGate 208 (.mul 207 199) = true := by decide +kernel
theorem term208_correct (V : ℕ → ℝ) (h : NodeEquations V) : term208 realArithmetic V = V 208 := by
  rw [term208,term207_correct V h,term199_correct V h]
  exact (h 208 (.mul 207 199) gate208).symm
def term209 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term208 A v) (v 25)
private theorem gate209 : checkedNodeGate 209 (.add 208 25) = true := by decide +kernel
theorem term209_correct (V : ℕ → ℝ) (h : NodeEquations V) : term209 realArithmetic V = V 209 := by
  rw [term209,term208_correct V h]
  exact (h 209 (.add 208 25) gate209).symm
def term210 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term209 A v) (term199 A v)
private theorem gate210 : checkedNodeGate 210 (.mul 209 199) = true := by decide +kernel
theorem term210_correct (V : ℕ → ℝ) (h : NodeEquations V) : term210 realArithmetic V = V 210 := by
  rw [term210,term209_correct V h,term199_correct V h]
  exact (h 210 (.mul 209 199) gate210).symm
def term211 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term210 A v) (v 24)
private theorem gate211 : checkedNodeGate 211 (.add 210 24) = true := by decide +kernel
theorem term211_correct (V : ℕ → ℝ) (h : NodeEquations V) : term211 realArithmetic V = V 211 := by
  rw [term211,term210_correct V h]
  exact (h 211 (.add 210 24) gate211).symm
def term212 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term211 A v) (term199 A v)
private theorem gate212 : checkedNodeGate 212 (.mul 211 199) = true := by decide +kernel
theorem term212_correct (V : ℕ → ℝ) (h : NodeEquations V) : term212 realArithmetic V = V 212 := by
  rw [term212,term211_correct V h,term199_correct V h]
  exact (h 212 (.mul 211 199) gate212).symm
def term213 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term212 A v) (v 23)
private theorem gate213 : checkedNodeGate 213 (.add 212 23) = true := by decide +kernel
theorem term213_correct (V : ℕ → ℝ) (h : NodeEquations V) : term213 realArithmetic V = V 213 := by
  rw [term213,term212_correct V h]
  exact (h 213 (.add 212 23) gate213).symm
def term214 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term213 A v) (term199 A v)
private theorem gate214 : checkedNodeGate 214 (.mul 213 199) = true := by decide +kernel
theorem term214_correct (V : ℕ → ℝ) (h : NodeEquations V) : term214 realArithmetic V = V 214 := by
  rw [term214,term213_correct V h,term199_correct V h]
  exact (h 214 (.mul 213 199) gate214).symm
def term215 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term214 A v) (v 22)
private theorem gate215 : checkedNodeGate 215 (.add 214 22) = true := by decide +kernel
theorem term215_correct (V : ℕ → ℝ) (h : NodeEquations V) : term215 realArithmetic V = V 215 := by
  rw [term215,term214_correct V h]
  exact (h 215 (.add 214 22) gate215).symm
def term216 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 30) (term169 A v)
private theorem gate216 : checkedNodeGate 216 (.mul 30 169) = true := by decide +kernel
theorem term216_correct (V : ℕ → ℝ) (h : NodeEquations V) : term216 realArithmetic V = V 216 := by
  rw [term216,term169_correct V h]
  exact (h 216 (.mul 30 169) gate216).symm
def term217 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term216 A v) (term199 A v)
private theorem gate217 : checkedNodeGate 217 (.mul 216 199) = true := by decide +kernel
theorem term217_correct (V : ℕ → ℝ) (h : NodeEquations V) : term217 realArithmetic V = V 217 := by
  rw [term217,term216_correct V h,term199_correct V h]
  exact (h 217 (.mul 216 199) gate217).symm
def term218 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 29) (term173 A v)
private theorem gate218 : checkedNodeGate 218 (.mul 29 173) = true := by decide +kernel
theorem term218_correct (V : ℕ → ℝ) (h : NodeEquations V) : term218 realArithmetic V = V 218 := by
  rw [term218,term173_correct V h]
  exact (h 218 (.mul 29 173) gate218).symm
def term219 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term217 A v) (term218 A v)
private theorem gate219 : checkedNodeGate 219 (.add 217 218) = true := by decide +kernel
theorem term219_correct (V : ℕ → ℝ) (h : NodeEquations V) : term219 realArithmetic V = V 219 := by
  rw [term219,term217_correct V h,term218_correct V h]
  exact (h 219 (.add 217 218) gate219).symm
def term220 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term219 A v) (term199 A v)
private theorem gate220 : checkedNodeGate 220 (.mul 219 199) = true := by decide +kernel
theorem term220_correct (V : ℕ → ℝ) (h : NodeEquations V) : term220 realArithmetic V = V 220 := by
  rw [term220,term219_correct V h,term199_correct V h]
  exact (h 220 (.mul 219 199) gate220).symm
def term221 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 28) (term177 A v)
private theorem gate221 : checkedNodeGate 221 (.mul 28 177) = true := by decide +kernel
theorem term221_correct (V : ℕ → ℝ) (h : NodeEquations V) : term221 realArithmetic V = V 221 := by
  rw [term221,term177_correct V h]
  exact (h 221 (.mul 28 177) gate221).symm
def term222 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term220 A v) (term221 A v)
private theorem gate222 : checkedNodeGate 222 (.add 220 221) = true := by decide +kernel
theorem term222_correct (V : ℕ → ℝ) (h : NodeEquations V) : term222 realArithmetic V = V 222 := by
  rw [term222,term220_correct V h,term221_correct V h]
  exact (h 222 (.add 220 221) gate222).symm
def term223 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term222 A v) (term199 A v)
private theorem gate223 : checkedNodeGate 223 (.mul 222 199) = true := by decide +kernel
theorem term223_correct (V : ℕ → ℝ) (h : NodeEquations V) : term223 realArithmetic V = V 223 := by
  rw [term223,term222_correct V h,term199_correct V h]
  exact (h 223 (.mul 222 199) gate223).symm
def term224 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 27) (term181 A v)
private theorem gate224 : checkedNodeGate 224 (.mul 27 181) = true := by decide +kernel
theorem term224_correct (V : ℕ → ℝ) (h : NodeEquations V) : term224 realArithmetic V = V 224 := by
  rw [term224,term181_correct V h]
  exact (h 224 (.mul 27 181) gate224).symm
def term225 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term223 A v) (term224 A v)
private theorem gate225 : checkedNodeGate 225 (.add 223 224) = true := by decide +kernel
theorem term225_correct (V : ℕ → ℝ) (h : NodeEquations V) : term225 realArithmetic V = V 225 := by
  rw [term225,term223_correct V h,term224_correct V h]
  exact (h 225 (.add 223 224) gate225).symm
def term226 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term225 A v) (term199 A v)
private theorem gate226 : checkedNodeGate 226 (.mul 225 199) = true := by decide +kernel
theorem term226_correct (V : ℕ → ℝ) (h : NodeEquations V) : term226 realArithmetic V = V 226 := by
  rw [term226,term225_correct V h,term199_correct V h]
  exact (h 226 (.mul 225 199) gate226).symm
def term227 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 26) (term185 A v)
private theorem gate227 : checkedNodeGate 227 (.mul 26 185) = true := by decide +kernel
theorem term227_correct (V : ℕ → ℝ) (h : NodeEquations V) : term227 realArithmetic V = V 227 := by
  rw [term227,term185_correct V h]
  exact (h 227 (.mul 26 185) gate227).symm
def term228 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term226 A v) (term227 A v)
private theorem gate228 : checkedNodeGate 228 (.add 226 227) = true := by decide +kernel
theorem term228_correct (V : ℕ → ℝ) (h : NodeEquations V) : term228 realArithmetic V = V 228 := by
  rw [term228,term226_correct V h,term227_correct V h]
  exact (h 228 (.add 226 227) gate228).symm
def term229 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term228 A v) (term199 A v)
private theorem gate229 : checkedNodeGate 229 (.mul 228 199) = true := by decide +kernel
theorem term229_correct (V : ℕ → ℝ) (h : NodeEquations V) : term229 realArithmetic V = V 229 := by
  rw [term229,term228_correct V h,term199_correct V h]
  exact (h 229 (.mul 228 199) gate229).symm
def term230 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 25) (term189 A v)
private theorem gate230 : checkedNodeGate 230 (.mul 25 189) = true := by decide +kernel
theorem term230_correct (V : ℕ → ℝ) (h : NodeEquations V) : term230 realArithmetic V = V 230 := by
  rw [term230,term189_correct V h]
  exact (h 230 (.mul 25 189) gate230).symm
def term231 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term229 A v) (term230 A v)
private theorem gate231 : checkedNodeGate 231 (.add 229 230) = true := by decide +kernel
theorem term231_correct (V : ℕ → ℝ) (h : NodeEquations V) : term231 realArithmetic V = V 231 := by
  rw [term231,term229_correct V h,term230_correct V h]
  exact (h 231 (.add 229 230) gate231).symm
def term232 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term231 A v) (term199 A v)
private theorem gate232 : checkedNodeGate 232 (.mul 231 199) = true := by decide +kernel
theorem term232_correct (V : ℕ → ℝ) (h : NodeEquations V) : term232 realArithmetic V = V 232 := by
  rw [term232,term231_correct V h,term199_correct V h]
  exact (h 232 (.mul 231 199) gate232).symm
def term233 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 24) (term126 A v)
private theorem gate233 : checkedNodeGate 233 (.mul 24 126) = true := by decide +kernel
theorem term233_correct (V : ℕ → ℝ) (h : NodeEquations V) : term233 realArithmetic V = V 233 := by
  rw [term233,term126_correct V h]
  exact (h 233 (.mul 24 126) gate233).symm
def term234 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term232 A v) (term233 A v)
private theorem gate234 : checkedNodeGate 234 (.add 232 233) = true := by decide +kernel
theorem term234_correct (V : ℕ → ℝ) (h : NodeEquations V) : term234 realArithmetic V = V 234 := by
  rw [term234,term232_correct V h,term233_correct V h]
  exact (h 234 (.add 232 233) gate234).symm
def term235 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term234 A v) (term199 A v)
private theorem gate235 : checkedNodeGate 235 (.mul 234 199) = true := by decide +kernel
theorem term235_correct (V : ℕ → ℝ) (h : NodeEquations V) : term235 realArithmetic V = V 235 := by
  rw [term235,term234_correct V h,term199_correct V h]
  exact (h 235 (.mul 234 199) gate235).symm
def term236 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 23) (term95 A v)
private theorem gate236 : checkedNodeGate 236 (.mul 23 95) = true := by decide +kernel
theorem term236_correct (V : ℕ → ℝ) (h : NodeEquations V) : term236 realArithmetic V = V 236 := by
  rw [term236,term95_correct V h]
  exact (h 236 (.mul 23 95) gate236).symm
def term237 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term235 A v) (term236 A v)
private theorem gate237 : checkedNodeGate 237 (.add 235 236) = true := by decide +kernel
theorem term237_correct (V : ℕ → ℝ) (h : NodeEquations V) : term237 realArithmetic V = V 237 := by
  rw [term237,term235_correct V h,term236_correct V h]
  exact (h 237 (.add 235 236) gate237).symm
def term238 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term153 A v) (term215 A v)
private theorem gate238 : checkedNodeGate 238 (.mul 153 215) = true := by decide +kernel
theorem term238_correct (V : ℕ → ℝ) (h : NodeEquations V) : term238 realArithmetic V = V 238 := by
  rw [term238,term153_correct V h,term215_correct V h]
  exact (h 238 (.mul 153 215) gate238).symm
def term239 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term114 A v)
private theorem gate239 : checkedNodeGate 239 (.inv 114) = true := by decide +kernel
theorem term239_correct (V : ℕ → ℝ) (h : NodeEquations V) : term239 realArithmetic V = V 239 := by
  rw [term239,term114_correct V h]
  exact (h 239 (.inv 114) gate239).symm
def term240 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term238 A v) (term239 A v)
private theorem gate240 : checkedNodeGate 240 (.mul 238 239) = true := by decide +kernel
theorem term240_correct (V : ℕ → ℝ) (h : NodeEquations V) : term240 realArithmetic V = V 240 := by
  rw [term240,term238_correct V h,term239_correct V h]
  exact (h 240 (.mul 238 239) gate240).symm
def term241 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.log (term240 A v)
private theorem gate241 : checkedNodeGate 241 (.log 240) = true := by decide +kernel
theorem term241_correct (V : ℕ → ℝ) (h : NodeEquations V) : term241 realArithmetic V = V 241 := by
  rw [term241,term240_correct V h]
  exact (h 241 (.log 240) gate241).symm
def term242 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term241 A v)
private theorem gate242 : checkedNodeGate 242 (.neg 241) = true := by decide +kernel
theorem term242_correct (V : ℕ → ℝ) (h : NodeEquations V) : term242 realArithmetic V = V 242 := by
  rw [term242,term241_correct V h]
  exact (h 242 (.neg 241) gate242).symm
def term243 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (v 8)
private theorem gate243 : checkedNodeGate 243 (.neg 8) = true := by decide +kernel
theorem term243_correct (V : ℕ → ℝ) (h : NodeEquations V) : term243 realArithmetic V = V 243 := by
  rw [term243]
  exact (h 243 (.neg 8) gate243).symm
def term244 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term124 A v) (term243 A v)
private theorem gate244 : checkedNodeGate 244 (.add 124 243) = true := by decide +kernel
theorem term244_correct (V : ℕ → ℝ) (h : NodeEquations V) : term244 realArithmetic V = V 244 := by
  rw [term244,term124_correct V h,term243_correct V h]
  exact (h 244 (.add 124 243) gate244).symm
def term245 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 6) (term244 A v)
private theorem gate245 : checkedNodeGate 245 (.mul 6 244) = true := by decide +kernel
theorem term245_correct (V : ℕ → ℝ) (h : NodeEquations V) : term245 realArithmetic V = V 245 := by
  rw [term245,term244_correct V h]
  exact (h 245 (.mul 6 244) gate245).symm
def term246 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term242 A v) (term245 A v)
private theorem gate246 : checkedNodeGate 246 (.add 242 245) = true := by decide +kernel
theorem term246_correct (V : ℕ → ℝ) (h : NodeEquations V) : term246 realArithmetic V = V 246 := by
  rw [term246,term242_correct V h,term245_correct V h]
  exact (h 246 (.add 242 245) gate246).symm
def term247 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term153 A v)
private theorem gate247 : checkedNodeGate 247 (.inv 153) = true := by decide +kernel
theorem term247_correct (V : ℕ → ℝ) (h : NodeEquations V) : term247 realArithmetic V = V 247 := by
  rw [term247,term153_correct V h]
  exact (h 247 (.inv 153) gate247).symm
def term248 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term95 A v) (term247 A v)
private theorem gate248 : checkedNodeGate 248 (.mul 95 247) = true := by decide +kernel
theorem term248_correct (V : ℕ → ℝ) (h : NodeEquations V) : term248 realArithmetic V = V 248 := by
  rw [term248,term95_correct V h,term247_correct V h]
  exact (h 248 (.mul 95 247) gate248).symm
def term249 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term153 A v) (term126 A v)
private theorem gate249 : checkedNodeGate 249 (.mul 153 126) = true := by decide +kernel
theorem term249_correct (V : ℕ → ℝ) (h : NodeEquations V) : term249 realArithmetic V = V 249 := by
  rw [term249,term153_correct V h,term126_correct V h]
  exact (h 249 (.mul 153 126) gate249).symm
def term250 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term249 A v) (term237 A v)
private theorem gate250 : checkedNodeGate 250 (.mul 249 237) = true := by decide +kernel
theorem term250_correct (V : ℕ → ℝ) (h : NodeEquations V) : term250 realArithmetic V = V 250 := by
  rw [term250,term249_correct V h,term237_correct V h]
  exact (h 250 (.mul 249 237) gate250).symm
def term251 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term215 A v)
private theorem gate251 : checkedNodeGate 251 (.inv 215) = true := by decide +kernel
theorem term251_correct (V : ℕ → ℝ) (h : NodeEquations V) : term251 realArithmetic V = V 251 := by
  rw [term251,term215_correct V h]
  exact (h 251 (.inv 215) gate251).symm
def term252 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term250 A v) (term251 A v)
private theorem gate252 : checkedNodeGate 252 (.mul 250 251) = true := by decide +kernel
theorem term252_correct (V : ℕ → ℝ) (h : NodeEquations V) : term252 realArithmetic V = V 252 := by
  rw [term252,term250_correct V h,term251_correct V h]
  exact (h 252 (.mul 250 251) gate252).symm
def term253 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term248 A v) (term252 A v)
private theorem gate253 : checkedNodeGate 253 (.add 248 252) = true := by decide +kernel
theorem term253_correct (V : ℕ → ℝ) (h : NodeEquations V) : term253 realArithmetic V = V 253 := by
  rw [term253,term248_correct V h,term252_correct V h]
  exact (h 253 (.add 248 252) gate253).symm
def term254 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term197 A v) (term253 A v)
private theorem gate254 : checkedNodeGate 254 (.mul 197 253) = true := by decide +kernel
theorem term254_correct (V : ℕ → ℝ) (h : NodeEquations V) : term254 realArithmetic V = V 254 := by
  rw [term254,term197_correct V h,term253_correct V h]
  exact (h 254 (.mul 197 253) gate254).symm
def term255 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term254 A v)
private theorem gate255 : checkedNodeGate 255 (.neg 254) = true := by decide +kernel
theorem term255_correct (V : ℕ → ℝ) (h : NodeEquations V) : term255 realArithmetic V = V 255 := by
  rw [term255,term254_correct V h]
  exact (h 255 (.neg 254) gate255).symm
def term256 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 6) (term255 A v)
private theorem gate256 : checkedNodeGate 256 (.add 6 255) = true := by decide +kernel
theorem term256_correct (V : ℕ → ℝ) (h : NodeEquations V) : term256 realArithmetic V = V 256 := by
  rw [term256,term255_correct V h]
  exact (h 256 (.add 6 255) gate256).symm
def term257 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term128 A v)
private theorem gate257 : checkedNodeGate 257 (.neg 128) = true := by decide +kernel
theorem term257_correct (V : ℕ → ℝ) (h : NodeEquations V) : term257 realArithmetic V = V 257 := by
  rw [term257,term128_correct V h]
  exact (h 257 (.neg 128) gate257).symm
def term258 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 6) (term124 A v)
private theorem gate258 : checkedNodeGate 258 (.mul 6 124) = true := by decide +kernel
theorem term258_correct (V : ℕ → ℝ) (h : NodeEquations V) : term258 realArithmetic V = V 258 := by
  rw [term258,term124_correct V h]
  exact (h 258 (.mul 6 124) gate258).symm
def term259 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term258 A v) (term127 A v)
private theorem gate259 : checkedNodeGate 259 (.mul 258 127) = true := by decide +kernel
theorem term259_correct (V : ℕ → ℝ) (h : NodeEquations V) : term259 realArithmetic V = V 259 := by
  rw [term259,term258_correct V h,term127_correct V h]
  exact (h 259 (.mul 258 127) gate259).symm
def term260 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term257 A v) (term259 A v)
private theorem gate260 : checkedNodeGate 260 (.add 257 259) = true := by decide +kernel
theorem term260_correct (V : ℕ → ℝ) (h : NodeEquations V) : term260 realArithmetic V = V 260 := by
  rw [term260,term257_correct V h,term259_correct V h]
  exact (h 260 (.add 257 259) gate260).symm
end Smale7.C07
