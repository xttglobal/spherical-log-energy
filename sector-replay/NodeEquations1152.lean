/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations1088
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term1221 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1218 A v) (term1220 A v)
private theorem gate1221 : checkedNodeGate 1221 (.mul 1218 1220) = true := by decide +kernel
theorem term1221_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1221 realArithmetic V = V 1221 := by
  rw [term1221,term1218_correct V h,term1220_correct V h]
  exact (h 1221 (.mul 1218 1220) gate1221).symm
def term1222 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1212 A v) (term1221 A v)
private theorem gate1222 : checkedNodeGate 1222 (.add 1212 1221) = true := by decide +kernel
theorem term1222_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1222 realArithmetic V = V 1222 := by
  rw [term1222,term1212_correct V h,term1221_correct V h]
  exact (h 1222 (.add 1212 1221) gate1222).symm
def term1223 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 5184
private theorem gate1223 : checkedNodeGate 1223 (.constant (5184:ℚ)) = true := by decide +kernel
theorem term1223_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1223 realArithmetic V = V 1223 := by
  rw [term1223]
  have hh := h 1223 (.constant (5184:ℚ)) gate1223
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1224 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term1223 A v)
private theorem gate1224 : checkedNodeGate 1224 (.mul 451 1223) = true := by decide +kernel
theorem term1224_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1224 realArithmetic V = V 1224 := by
  rw [term1224,term451_correct V h,term1223_correct V h]
  exact (h 1224 (.mul 451 1223) gate1224).symm
def term1225 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1224 A v) (term451 A v)
private theorem gate1225 : checkedNodeGate 1225 (.mul 1224 451) = true := by decide +kernel
theorem term1225_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1225 realArithmetic V = V 1225 := by
  rw [term1225,term1224_correct V h,term451_correct V h]
  exact (h 1225 (.mul 1224 451) gate1225).symm
def term1226 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term455 A v)
private theorem gate1226 : checkedNodeGate 1226 (.mul 455 455) = true := by decide +kernel
theorem term1226_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1226 realArithmetic V = V 1226 := by
  rw [term1226,term455_correct V h]
  exact (h 1226 (.mul 455 455) gate1226).symm
def term1227 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1225 A v) (term1226 A v)
private theorem gate1227 : checkedNodeGate 1227 (.add 1225 1226) = true := by decide +kernel
theorem term1227_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1227 realArithmetic V = V 1227 := by
  rw [term1227,term1225_correct V h,term1226_correct V h]
  exact (h 1227 (.add 1225 1226) gate1227).symm
def term1228 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1227 A v) (term95 A v)
private theorem gate1228 : checkedNodeGate 1228 (.mul 1227 95) = true := by decide +kernel
theorem term1228_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1228 realArithmetic V = V 1228 := by
  rw [term1228,term1227_correct V h,term95_correct V h]
  exact (h 1228 (.mul 1227 95) gate1228).symm
def term1229 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term522 A v)
private theorem gate1229 : checkedNodeGate 1229 (.inv 522) = true := by decide +kernel
theorem term1229_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1229 realArithmetic V = V 1229 := by
  rw [term1229,term522_correct V h]
  exact (h 1229 (.inv 522) gate1229).symm
def term1230 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1228 A v) (term1229 A v)
private theorem gate1230 : checkedNodeGate 1230 (.mul 1228 1229) = true := by decide +kernel
theorem term1230_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1230 realArithmetic V = V 1230 := by
  rw [term1230,term1228_correct V h,term1229_correct V h]
  exact (h 1230 (.mul 1228 1229) gate1230).symm
def term1231 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1222 A v) (term1230 A v)
private theorem gate1231 : checkedNodeGate 1231 (.add 1222 1230) = true := by decide +kernel
theorem term1231_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1231 realArithmetic V = V 1231 := by
  rw [term1231,term1222_correct V h,term1230_correct V h]
  exact (h 1231 (.add 1222 1230) gate1231).symm
def term1232 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term95 A v) (term267 A v)
private theorem gate1232 : checkedNodeGate 1232 (.mul 95 267) = true := by decide +kernel
theorem term1232_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1232 realArithmetic V = V 1232 := by
  rw [term1232,term95_correct V h,term267_correct V h]
  exact (h 1232 (.mul 95 267) gate1232).symm
def term1233 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 6) (term1232 A v)
private theorem gate1233 : checkedNodeGate 1233 (.mul 6 1232) = true := by decide +kernel
theorem term1233_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1233 realArithmetic V = V 1233 := by
  rw [term1233,term1232_correct V h]
  exact (h 1233 (.mul 6 1232) gate1233).symm
def term1234 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1233 A v) (term494 A v)
private theorem gate1234 : checkedNodeGate 1234 (.mul 1233 494) = true := by decide +kernel
theorem term1234_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1234 realArithmetic V = V 1234 := by
  rw [term1234,term1233_correct V h,term494_correct V h]
  exact (h 1234 (.mul 1233 494) gate1234).symm
def term1235 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term124 A v) (term127 A v)
private theorem gate1235 : checkedNodeGate 1235 (.mul 124 127) = true := by decide +kernel
theorem term1235_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1235 realArithmetic V = V 1235 := by
  rw [term1235,term124_correct V h,term127_correct V h]
  exact (h 1235 (.mul 124 127) gate1235).symm
def term1236 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term1235 A v)
private theorem gate1236 : checkedNodeGate 1236 (.neg 1235) = true := by decide +kernel
theorem term1236_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1236 realArithmetic V = V 1236 := by
  rw [term1236,term1235_correct V h]
  exact (h 1236 (.neg 1235) gate1236).symm
def term1237 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1234 A v) (term1236 A v)
private theorem gate1237 : checkedNodeGate 1237 (.add 1234 1236) = true := by decide +kernel
theorem term1237_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1237 realArithmetic V = V 1237 := by
  rw [term1237,term1234_correct V h,term1236_correct V h]
  exact (h 1237 (.add 1234 1236) gate1237).symm
def term1238 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 6) (term126 A v)
private theorem gate1238 : checkedNodeGate 1238 (.mul 6 126) = true := by decide +kernel
theorem term1238_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1238 realArithmetic V = V 1238 := by
  rw [term1238,term126_correct V h]
  exact (h 1238 (.mul 6 126) gate1238).symm
def term1239 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term1238 A v)
private theorem gate1239 : checkedNodeGate 1239 (.inv 1238) = true := by decide +kernel
theorem term1239_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1239 realArithmetic V = V 1239 := by
  rw [term1239,term1238_correct V h]
  exact (h 1239 (.inv 1238) gate1239).symm
def term1240 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term128 A v) (term1239 A v)
private theorem gate1240 : checkedNodeGate 1240 (.mul 128 1239) = true := by decide +kernel
theorem term1240_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1240 realArithmetic V = V 1240 := by
  rw [term1240,term128_correct V h,term1239_correct V h]
  exact (h 1240 (.mul 128 1239) gate1240).symm
def term1241 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1237 A v) (term1240 A v)
private theorem gate1241 : checkedNodeGate 1241 (.add 1237 1240) = true := by decide +kernel
theorem term1241_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1241 realArithmetic V = V 1241 := by
  rw [term1241,term1237_correct V h,term1240_correct V h]
  exact (h 1241 (.add 1237 1240) gate1241).symm
def term1242 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term95 A v) (term262 A v)
private theorem gate1242 : checkedNodeGate 1242 (.mul 95 262) = true := by decide +kernel
theorem term1242_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1242 realArithmetic V = V 1242 := by
  rw [term1242,term95_correct V h,term262_correct V h]
  exact (h 1242 (.mul 95 262) gate1242).symm
def term1243 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term1242 A v)
private theorem gate1243 : checkedNodeGate 1243 (.neg 1242) = true := by decide +kernel
theorem term1243_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1243 realArithmetic V = V 1243 := by
  rw [term1243,term1242_correct V h]
  exact (h 1243 (.neg 1242) gate1243).symm
def term1244 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term124 A v) (term1243 A v)
private theorem gate1244 : checkedNodeGate 1244 (.add 124 1243) = true := by decide +kernel
theorem term1244_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1244 realArithmetic V = V 1244 := by
  rw [term1244,term124_correct V h,term1243_correct V h]
  exact (h 1244 (.add 124 1243) gate1244).symm
def term1245 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term246 A v) (term1244 A v)
private theorem gate1245 : checkedNodeGate 1245 (.mul 246 1244) = true := by decide +kernel
theorem term1245_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1245 realArithmetic V = V 1245 := by
  rw [term1245,term246_correct V h,term1244_correct V h]
  exact (h 1245 (.mul 246 1244) gate1245).symm
def term1246 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term1245 A v)
private theorem gate1246 : checkedNodeGate 1246 (.neg 1245) = true := by decide +kernel
theorem term1246_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1246 realArithmetic V = V 1246 := by
  rw [term1246,term1245_correct V h]
  exact (h 1246 (.neg 1245) gate1246).symm
def term1247 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1241 A v) (term1246 A v)
private theorem gate1247 : checkedNodeGate 1247 (.add 1241 1246) = true := by decide +kernel
theorem term1247_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1247 realArithmetic V = V 1247 := by
  rw [term1247,term1241_correct V h,term1246_correct V h]
  exact (h 1247 (.add 1241 1246) gate1247).symm
def term1248 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1231 A v) (term1239 A v)
private theorem gate1248 : checkedNodeGate 1248 (.mul 1231 1239) = true := by decide +kernel
theorem term1248_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1248 realArithmetic V = V 1248 := by
  rw [term1248,term1231_correct V h,term1239_correct V h]
  exact (h 1248 (.mul 1231 1239) gate1248).symm
def term1249 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term1248 A v)
private theorem gate1249 : checkedNodeGate 1249 (.neg 1248) = true := by decide +kernel
theorem term1249_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1249 realArithmetic V = V 1249 := by
  rw [term1249,term1248_correct V h]
  exact (h 1249 (.neg 1248) gate1249).symm
def term1250 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1247 A v) (term1249 A v)
private theorem gate1250 : checkedNodeGate 1250 (.add 1247 1249) = true := by decide +kernel
theorem term1250_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1250 realArithmetic V = V 1250 := by
  rw [term1250,term1247_correct V h,term1249_correct V h]
  exact (h 1250 (.add 1247 1249) gate1250).symm
def term1251 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 3) (term124 A v)
private theorem gate1251 : checkedNodeGate 1251 (.mul 3 124) = true := by decide +kernel
theorem term1251_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1251 realArithmetic V = V 1251 := by
  rw [term1251,term124_correct V h]
  exact (h 1251 (.mul 3 124) gate1251).symm
def term1252 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1251 A v) (term127 A v)
private theorem gate1252 : checkedNodeGate 1252 (.mul 1251 127) = true := by decide +kernel
theorem term1252_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1252 realArithmetic V = V 1252 := by
  rw [term1252,term1251_correct V h,term127_correct V h]
  exact (h 1252 (.mul 1251 127) gate1252).symm
def term1253 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term1252 A v)
private theorem gate1253 : checkedNodeGate 1253 (.neg 1252) = true := by decide +kernel
theorem term1253_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1253 realArithmetic V = V 1253 := by
  rw [term1253,term1252_correct V h]
  exact (h 1253 (.neg 1252) gate1253).symm
def term1254 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1250 A v) (term1253 A v)
private theorem gate1254 : checkedNodeGate 1254 (.add 1250 1253) = true := by decide +kernel
theorem term1254_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1254 realArithmetic V = V 1254 := by
  rw [term1254,term1250_correct V h,term1253_correct V h]
  exact (h 1254 (.add 1250 1253) gate1254).symm
def term1255 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (v 4)
private theorem gate1255 : checkedNodeGate 1255 (.neg 4) = true := by decide +kernel
theorem term1255_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1255 realArithmetic V = V 1255 := by
  rw [term1255]
  exact (h 1255 (.neg 4) gate1255).symm
def term1256 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1254 A v) (term1255 A v)
private theorem gate1256 : checkedNodeGate 1256 (.add 1254 1255) = true := by decide +kernel
theorem term1256_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1256 realArithmetic V = V 1256 := by
  rw [term1256,term1254_correct V h,term1255_correct V h]
  exact (h 1256 (.add 1254 1255) gate1256).symm
def term1257 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 44) (term1256 A v)
private theorem gate1257 : checkedNodeGate 1257 (.mul 44 1256) = true := by decide +kernel
theorem term1257_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1257 realArithmetic V = V 1257 := by
  rw [term1257,term1256_correct V h]
  exact (h 1257 (.mul 44 1256) gate1257).symm
end Smale7.C07
