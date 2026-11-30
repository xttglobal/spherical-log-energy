/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations128
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term261 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (v 2) (term177 A v)
private theorem gate261 : checkedNodeGate 261 (.mul 2 177) = true := by decide +kernel
theorem term261_correct (V : ℕ → ℝ) (h : NodeEquations V) : term261 realArithmetic V = V 261 := by
  rw [term261,term177_correct V h]
  exact (h 261 (.mul 2 177) gate261).symm
def term262 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (v 6)
private theorem gate262 : checkedNodeGate 262 (.inv 6) = true := by decide +kernel
theorem term262_correct (V : ℕ → ℝ) (h : NodeEquations V) : term262 realArithmetic V = V 262 := by
  rw [term262]
  exact (h 262 (.inv 6) gate262).symm
def term263 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term261 A v) (term262 A v)
private theorem gate263 : checkedNodeGate 263 (.mul 261 262) = true := by decide +kernel
theorem term263_correct (V : ℕ → ℝ) (h : NodeEquations V) : term263 realArithmetic V = V 263 := by
  rw [term263,term261_correct V h,term262_correct V h]
  exact (h 263 (.mul 261 262) gate263).symm
def term264 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term263 A v) (term263 A v)
private theorem gate264 : checkedNodeGate 264 (.mul 263 263) = true := by decide +kernel
theorem term264_correct (V : ℕ → ℝ) (h : NodeEquations V) : term264 realArithmetic V = V 264 := by
  rw [term264,term263_correct V h]
  exact (h 264 (.mul 263 263) gate264).symm
def term265 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term95 A v) (term264 A v)
private theorem gate265 : checkedNodeGate 265 (.mul 95 264) = true := by decide +kernel
theorem term265_correct (V : ℕ → ℝ) (h : NodeEquations V) : term265 realArithmetic V = V 265 := by
  rw [term265,term95_correct V h,term264_correct V h]
  exact (h 265 (.mul 95 264) gate265).symm
def term266 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term95 A v) (term124 A v)
private theorem gate266 : checkedNodeGate 266 (.mul 95 124) = true := by decide +kernel
theorem term266_correct (V : ℕ → ℝ) (h : NodeEquations V) : term266 realArithmetic V = V 266 := by
  rw [term266,term95_correct V h,term124_correct V h]
  exact (h 266 (.mul 95 124) gate266).symm
def term267 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term124 A v) (term124 A v)
private theorem gate267 : checkedNodeGate 267 (.mul 124 124) = true := by decide +kernel
theorem term267_correct (V : ℕ → ℝ) (h : NodeEquations V) : term267 realArithmetic V = V 267 := by
  rw [term267,term124_correct V h]
  exact (h 267 (.mul 124 124) gate267).symm
def term268 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term266 A v) (term267 A v)
private theorem gate268 : checkedNodeGate 268 (.mul 266 267) = true := by decide +kernel
theorem term268_correct (V : ℕ → ℝ) (h : NodeEquations V) : term268 realArithmetic V = V 268 := by
  rw [term268,term266_correct V h,term267_correct V h]
  exact (h 268 (.mul 266 267) gate268).symm
def term269 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term268 A v) (v 31)
private theorem gate269 : checkedNodeGate 269 (.mul 268 31) = true := by decide +kernel
theorem term269_correct (V : ℕ → ℝ) (h : NodeEquations V) : term269 realArithmetic V = V 269 := by
  rw [term269,term268_correct V h]
  exact (h 269 (.mul 268 31) gate269).symm
def term270 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.minusOne
private theorem gate270 : checkedNodeGate 270 (.constant (-1:ℚ)) = true := by decide +kernel
theorem term270_correct (V : ℕ → ℝ) (h : NodeEquations V) : term270 realArithmetic V = V 270 := by
  rw [term270]
  have hh := h 270 (.constant (-1:ℚ)) gate270
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term271 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term270 A v)
private theorem gate271 : checkedNodeGate 271 (.neg 270) = true := by decide +kernel
theorem term271_correct (V : ℕ → ℝ) (h : NodeEquations V) : term271 realArithmetic V = V 271 := by
  rw [term271,term270_correct V h]
  exact (h 271 (.neg 270) gate271).symm
def term272 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 45) (term271 A v)
private theorem gate272 : checkedNodeGate 272 (.add 45 271) = true := by decide +kernel
theorem term272_correct (V : ℕ → ℝ) (h : NodeEquations V) : term272 realArithmetic V = V 272 := by
  rw [term272,term271_correct V h]
  exact (h 272 (.add 45 271) gate272).symm
def term273 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term272 A v)
private theorem gate273 : checkedNodeGate 273 (.mul 265 272) = true := by decide +kernel
theorem term273_correct (V : ℕ → ℝ) (h : NodeEquations V) : term273 realArithmetic V = V 273 := by
  rw [term273,term265_correct V h,term272_correct V h]
  exact (h 273 (.mul 265 272) gate273).symm
def term274 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term273 A v) (term270 A v)
private theorem gate274 : checkedNodeGate 274 (.add 273 270) = true := by decide +kernel
theorem term274_correct (V : ℕ → ℝ) (h : NodeEquations V) : term274 realArithmetic V = V 274 := by
  rw [term274,term273_correct V h,term270_correct V h]
  exact (h 274 (.add 273 270) gate274).symm
def term275 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term269 A v) (term274 A v)
private theorem gate275 : checkedNodeGate 275 (.mul 269 274) = true := by decide +kernel
theorem term275_correct (V : ℕ → ℝ) (h : NodeEquations V) : term275 realArithmetic V = V 275 := by
  rw [term275,term269_correct V h,term274_correct V h]
  exact (h 275 (.mul 269 274) gate275).symm
def term276 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term263 A v)
private theorem gate276 : checkedNodeGate 276 (.neg 263) = true := by decide +kernel
theorem term276_correct (V : ℕ → ℝ) (h : NodeEquations V) : term276 realArithmetic V = V 276 := by
  rw [term276,term263_correct V h]
  exact (h 276 (.neg 263) gate276).symm
def term277 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term177 A v)
private theorem gate277 : checkedNodeGate 277 (.mul 276 177) = true := by decide +kernel
theorem term277_correct (V : ℕ → ℝ) (h : NodeEquations V) : term277 realArithmetic V = V 277 := by
  rw [term277,term276_correct V h,term177_correct V h]
  exact (h 277 (.mul 276 177) gate277).symm
def term278 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term277 A v) (term269 A v)
private theorem gate278 : checkedNodeGate 278 (.mul 277 269) = true := by decide +kernel
theorem term278_correct (V : ℕ → ℝ) (h : NodeEquations V) : term278 realArithmetic V = V 278 := by
  rw [term278,term277_correct V h,term269_correct V h]
  exact (h 278 (.mul 277 269) gate278).symm
def term279 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term278 A v) (v 57)
private theorem gate279 : checkedNodeGate 279 (.mul 278 57) = true := by decide +kernel
theorem term279_correct (V : ℕ → ℝ) (h : NodeEquations V) : term279 realArithmetic V = V 279 := by
  rw [term279,term278_correct V h]
  exact (h 279 (.mul 278 57) gate279).symm
def term280 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term115 A v) (term275 A v)
private theorem gate280 : checkedNodeGate 280 (.add 115 275) = true := by decide +kernel
theorem term280_correct (V : ℕ → ℝ) (h : NodeEquations V) : term280 realArithmetic V = V 280 := by
  rw [term280,term115_correct V h,term275_correct V h]
  exact (h 280 (.add 115 275) gate280).symm
def term281 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term275 A v) (term177 A v)
private theorem gate281 : checkedNodeGate 281 (.mul 275 177) = true := by decide +kernel
theorem term281_correct (V : ℕ → ℝ) (h : NodeEquations V) : term281 realArithmetic V = V 281 := by
  rw [term281,term275_correct V h,term177_correct V h]
  exact (h 281 (.mul 275 177) gate281).symm
def term282 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term115 A v) (term281 A v)
private theorem gate282 : checkedNodeGate 282 (.add 115 281) = true := by decide +kernel
theorem term282_correct (V : ℕ → ℝ) (h : NodeEquations V) : term282 realArithmetic V = V 282 := by
  rw [term282,term115_correct V h,term281_correct V h]
  exact (h 282 (.add 115 281) gate282).symm
def term283 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term269 A v) (term177 A v)
private theorem gate283 : checkedNodeGate 283 (.mul 269 177) = true := by decide +kernel
theorem term283_correct (V : ℕ → ℝ) (h : NodeEquations V) : term283 realArithmetic V = V 283 := by
  rw [term283,term269_correct V h,term177_correct V h]
  exact (h 283 (.mul 269 177) gate283).symm
def term284 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term283 A v) (v 57)
private theorem gate284 : checkedNodeGate 284 (.mul 283 57) = true := by decide +kernel
theorem term284_correct (V : ℕ → ℝ) (h : NodeEquations V) : term284 realArithmetic V = V 284 := by
  rw [term284,term283_correct V h]
  exact (h 284 (.mul 283 57) gate284).symm
def term285 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term115 A v) (term284 A v)
private theorem gate285 : checkedNodeGate 285 (.add 115 284) = true := by decide +kernel
theorem term285_correct (V : ℕ → ℝ) (h : NodeEquations V) : term285 realArithmetic V = V 285 := by
  rw [term285,term115_correct V h,term284_correct V h]
  exact (h 285 (.add 115 284) gate285).symm
def term286 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term268 A v) (term268 A v)
private theorem gate286 : checkedNodeGate 286 (.mul 268 268) = true := by decide +kernel
theorem term286_correct (V : ℕ → ℝ) (h : NodeEquations V) : term286 realArithmetic V = V 286 := by
  rw [term286,term268_correct V h]
  exact (h 286 (.mul 268 268) gate286).symm
def term287 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term286 A v) (v 32)
private theorem gate287 : checkedNodeGate 287 (.mul 286 32) = true := by decide +kernel
theorem term287_correct (V : ℕ → ℝ) (h : NodeEquations V) : term287 realArithmetic V = V 287 := by
  rw [term287,term286_correct V h]
  exact (h 287 (.mul 286 32) gate287).symm
def term288 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.neg (term95 A v)
private theorem gate288 : checkedNodeGate 288 (.neg 95) = true := by decide +kernel
theorem term288_correct (V : ℕ → ℝ) (h : NodeEquations V) : term288 realArithmetic V = V 288 := by
  rw [term288,term95_correct V h]
  exact (h 288 (.neg 95) gate288).symm
def term289 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 46) (term288 A v)
private theorem gate289 : checkedNodeGate 289 (.add 46 288) = true := by decide +kernel
theorem term289_correct (V : ℕ → ℝ) (h : NodeEquations V) : term289 realArithmetic V = V 289 := by
  rw [term289,term288_correct V h]
  exact (h 289 (.add 46 288) gate289).symm
def term290 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term289 A v)
private theorem gate290 : checkedNodeGate 290 (.mul 265 289) = true := by decide +kernel
theorem term290_correct (V : ℕ → ℝ) (h : NodeEquations V) : term290 realArithmetic V = V 290 := by
  rw [term290,term265_correct V h,term289_correct V h]
  exact (h 290 (.mul 265 289) gate290).symm
def term291 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term290 A v) (term95 A v)
private theorem gate291 : checkedNodeGate 291 (.add 290 95) = true := by decide +kernel
theorem term291_correct (V : ℕ → ℝ) (h : NodeEquations V) : term291 realArithmetic V = V 291 := by
  rw [term291,term290_correct V h,term95_correct V h]
  exact (h 291 (.add 290 95) gate291).symm
def term292 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term287 A v) (term291 A v)
private theorem gate292 : checkedNodeGate 292 (.mul 287 291) = true := by decide +kernel
theorem term292_correct (V : ℕ → ℝ) (h : NodeEquations V) : term292 realArithmetic V = V 292 := by
  rw [term292,term287_correct V h,term291_correct V h]
  exact (h 292 (.mul 287 291) gate292).symm
def term293 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term154 A v)
private theorem gate293 : checkedNodeGate 293 (.mul 276 154) = true := by decide +kernel
theorem term293_correct (V : ℕ → ℝ) (h : NodeEquations V) : term293 realArithmetic V = V 293 := by
  rw [term293,term276_correct V h,term154_correct V h]
  exact (h 293 (.mul 276 154) gate293).symm
def term294 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term293 A v) (term287 A v)
private theorem gate294 : checkedNodeGate 294 (.mul 293 287) = true := by decide +kernel
theorem term294_correct (V : ℕ → ℝ) (h : NodeEquations V) : term294 realArithmetic V = V 294 := by
  rw [term294,term293_correct V h,term287_correct V h]
  exact (h 294 (.mul 293 287) gate294).symm
def term295 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term294 A v) (v 58)
private theorem gate295 : checkedNodeGate 295 (.mul 294 58) = true := by decide +kernel
theorem term295_correct (V : ℕ → ℝ) (h : NodeEquations V) : term295 realArithmetic V = V 295 := by
  rw [term295,term294_correct V h]
  exact (h 295 (.mul 294 58) gate295).symm
def term296 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term280 A v) (term292 A v)
private theorem gate296 : checkedNodeGate 296 (.add 280 292) = true := by decide +kernel
theorem term296_correct (V : ℕ → ℝ) (h : NodeEquations V) : term296 realArithmetic V = V 296 := by
  rw [term296,term280_correct V h,term292_correct V h]
  exact (h 296 (.add 280 292) gate296).symm
def term297 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term292 A v) (term154 A v)
private theorem gate297 : checkedNodeGate 297 (.mul 292 154) = true := by decide +kernel
theorem term297_correct (V : ℕ → ℝ) (h : NodeEquations V) : term297 realArithmetic V = V 297 := by
  rw [term297,term292_correct V h,term154_correct V h]
  exact (h 297 (.mul 292 154) gate297).symm
def term298 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term282 A v) (term297 A v)
private theorem gate298 : checkedNodeGate 298 (.add 282 297) = true := by decide +kernel
theorem term298_correct (V : ℕ → ℝ) (h : NodeEquations V) : term298 realArithmetic V = V 298 := by
  rw [term298,term282_correct V h,term297_correct V h]
  exact (h 298 (.add 282 297) gate298).symm
def term299 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term287 A v) (term154 A v)
private theorem gate299 : checkedNodeGate 299 (.mul 287 154) = true := by decide +kernel
theorem term299_correct (V : ℕ → ℝ) (h : NodeEquations V) : term299 realArithmetic V = V 299 := by
  rw [term299,term287_correct V h,term154_correct V h]
  exact (h 299 (.mul 287 154) gate299).symm
def term300 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term299 A v) (v 58)
private theorem gate300 : checkedNodeGate 300 (.mul 299 58) = true := by decide +kernel
theorem term300_correct (V : ℕ → ℝ) (h : NodeEquations V) : term300 realArithmetic V = V 300 := by
  rw [term300,term299_correct V h]
  exact (h 300 (.mul 299 58) gate300).symm
def term301 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term285 A v) (term300 A v)
private theorem gate301 : checkedNodeGate 301 (.add 285 300) = true := by decide +kernel
theorem term301_correct (V : ℕ → ℝ) (h : NodeEquations V) : term301 realArithmetic V = V 301 := by
  rw [term301,term285_correct V h,term300_correct V h]
  exact (h 301 (.add 285 300) gate301).symm
def term302 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term286 A v) (term268 A v)
private theorem gate302 : checkedNodeGate 302 (.mul 286 268) = true := by decide +kernel
theorem term302_correct (V : ℕ → ℝ) (h : NodeEquations V) : term302 realArithmetic V = V 302 := by
  rw [term302,term286_correct V h,term268_correct V h]
  exact (h 302 (.mul 286 268) gate302).symm
def term303 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term302 A v) (v 33)
private theorem gate303 : checkedNodeGate 303 (.mul 302 33) = true := by decide +kernel
theorem term303_correct (V : ℕ → ℝ) (h : NodeEquations V) : term303 realArithmetic V = V 303 := by
  rw [term303,term302_correct V h]
  exact (h 303 (.mul 302 33) gate303).symm
def term304 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 47) (term271 A v)
private theorem gate304 : checkedNodeGate 304 (.add 47 271) = true := by decide +kernel
theorem term304_correct (V : ℕ → ℝ) (h : NodeEquations V) : term304 realArithmetic V = V 304 := by
  rw [term304,term271_correct V h]
  exact (h 304 (.add 47 271) gate304).symm
def term305 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term304 A v)
private theorem gate305 : checkedNodeGate 305 (.mul 265 304) = true := by decide +kernel
theorem term305_correct (V : ℕ → ℝ) (h : NodeEquations V) : term305 realArithmetic V = V 305 := by
  rw [term305,term265_correct V h,term304_correct V h]
  exact (h 305 (.mul 265 304) gate305).symm
def term306 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term305 A v) (term270 A v)
private theorem gate306 : checkedNodeGate 306 (.add 305 270) = true := by decide +kernel
theorem term306_correct (V : ℕ → ℝ) (h : NodeEquations V) : term306 realArithmetic V = V 306 := by
  rw [term306,term305_correct V h,term270_correct V h]
  exact (h 306 (.add 305 270) gate306).symm
def term307 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term303 A v) (term306 A v)
private theorem gate307 : checkedNodeGate 307 (.mul 303 306) = true := by decide +kernel
theorem term307_correct (V : ℕ → ℝ) (h : NodeEquations V) : term307 realArithmetic V = V 307 := by
  rw [term307,term303_correct V h,term306_correct V h]
  exact (h 307 (.mul 303 306) gate307).symm
def term308 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 18
private theorem gate308 : checkedNodeGate 308 (.constant (18:ℚ)) = true := by decide +kernel
theorem term308_correct (V : ℕ → ℝ) (h : NodeEquations V) : term308 realArithmetic V = V 308 := by
  rw [term308]
  have hh := h 308 (.constant (18:ℚ)) gate308
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term309 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term308 A v)
private theorem gate309 : checkedNodeGate 309 (.mul 276 308) = true := by decide +kernel
theorem term309_correct (V : ℕ → ℝ) (h : NodeEquations V) : term309 realArithmetic V = V 309 := by
  rw [term309,term276_correct V h,term308_correct V h]
  exact (h 309 (.mul 276 308) gate309).symm
def term310 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term309 A v) (term303 A v)
private theorem gate310 : checkedNodeGate 310 (.mul 309 303) = true := by decide +kernel
theorem term310_correct (V : ℕ → ℝ) (h : NodeEquations V) : term310 realArithmetic V = V 310 := by
  rw [term310,term309_correct V h,term303_correct V h]
  exact (h 310 (.mul 309 303) gate310).symm
def term311 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term310 A v) (v 59)
private theorem gate311 : checkedNodeGate 311 (.mul 310 59) = true := by decide +kernel
theorem term311_correct (V : ℕ → ℝ) (h : NodeEquations V) : term311 realArithmetic V = V 311 := by
  rw [term311,term310_correct V h]
  exact (h 311 (.mul 310 59) gate311).symm
def term312 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term296 A v) (term307 A v)
private theorem gate312 : checkedNodeGate 312 (.add 296 307) = true := by decide +kernel
theorem term312_correct (V : ℕ → ℝ) (h : NodeEquations V) : term312 realArithmetic V = V 312 := by
  rw [term312,term296_correct V h,term307_correct V h]
  exact (h 312 (.add 296 307) gate312).symm
def term313 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term307 A v) (term308 A v)
private theorem gate313 : checkedNodeGate 313 (.mul 307 308) = true := by decide +kernel
theorem term313_correct (V : ℕ → ℝ) (h : NodeEquations V) : term313 realArithmetic V = V 313 := by
  rw [term313,term307_correct V h,term308_correct V h]
  exact (h 313 (.mul 307 308) gate313).symm
def term314 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term298 A v) (term313 A v)
private theorem gate314 : checkedNodeGate 314 (.add 298 313) = true := by decide +kernel
theorem term314_correct (V : ℕ → ℝ) (h : NodeEquations V) : term314 realArithmetic V = V 314 := by
  rw [term314,term298_correct V h,term313_correct V h]
  exact (h 314 (.add 298 313) gate314).symm
def term315 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term303 A v) (term308 A v)
private theorem gate315 : checkedNodeGate 315 (.mul 303 308) = true := by decide +kernel
theorem term315_correct (V : ℕ → ℝ) (h : NodeEquations V) : term315 realArithmetic V = V 315 := by
  rw [term315,term303_correct V h,term308_correct V h]
  exact (h 315 (.mul 303 308) gate315).symm
def term316 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term315 A v) (v 59)
private theorem gate316 : checkedNodeGate 316 (.mul 315 59) = true := by decide +kernel
theorem term316_correct (V : ℕ → ℝ) (h : NodeEquations V) : term316 realArithmetic V = V 316 := by
  rw [term316,term315_correct V h]
  exact (h 316 (.mul 315 59) gate316).symm
def term317 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term301 A v) (term316 A v)
private theorem gate317 : checkedNodeGate 317 (.add 301 316) = true := by decide +kernel
theorem term317_correct (V : ℕ → ℝ) (h : NodeEquations V) : term317 realArithmetic V = V 317 := by
  rw [term317,term301_correct V h,term316_correct V h]
  exact (h 317 (.add 301 316) gate317).symm
def term318 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term302 A v) (term268 A v)
private theorem gate318 : checkedNodeGate 318 (.mul 302 268) = true := by decide +kernel
theorem term318_correct (V : ℕ → ℝ) (h : NodeEquations V) : term318 realArithmetic V = V 318 := by
  rw [term318,term302_correct V h,term268_correct V h]
  exact (h 318 (.mul 302 268) gate318).symm
def term319 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term318 A v) (v 34)
private theorem gate319 : checkedNodeGate 319 (.mul 318 34) = true := by decide +kernel
theorem term319_correct (V : ℕ → ℝ) (h : NodeEquations V) : term319 realArithmetic V = V 319 := by
  rw [term319,term318_correct V h]
  exact (h 319 (.mul 318 34) gate319).symm
def term320 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 48) (term288 A v)
private theorem gate320 : checkedNodeGate 320 (.add 48 288) = true := by decide +kernel
theorem term320_correct (V : ℕ → ℝ) (h : NodeEquations V) : term320 realArithmetic V = V 320 := by
  rw [term320,term288_correct V h]
  exact (h 320 (.add 48 288) gate320).symm
def term321 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term320 A v)
private theorem gate321 : checkedNodeGate 321 (.mul 265 320) = true := by decide +kernel
theorem term321_correct (V : ℕ → ℝ) (h : NodeEquations V) : term321 realArithmetic V = V 321 := by
  rw [term321,term265_correct V h,term320_correct V h]
  exact (h 321 (.mul 265 320) gate321).symm
def term322 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term321 A v) (term95 A v)
private theorem gate322 : checkedNodeGate 322 (.add 321 95) = true := by decide +kernel
theorem term322_correct (V : ℕ → ℝ) (h : NodeEquations V) : term322 realArithmetic V = V 322 := by
  rw [term322,term321_correct V h,term95_correct V h]
  exact (h 322 (.add 321 95) gate322).symm
def term323 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term319 A v) (term322 A v)
private theorem gate323 : checkedNodeGate 323 (.mul 319 322) = true := by decide +kernel
theorem term323_correct (V : ℕ → ℝ) (h : NodeEquations V) : term323 realArithmetic V = V 323 := by
  rw [term323,term319_correct V h,term322_correct V h]
  exact (h 323 (.mul 319 322) gate323).symm
def term324 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 24
private theorem gate324 : checkedNodeGate 324 (.constant (24:ℚ)) = true := by decide +kernel
theorem term324_correct (V : ℕ → ℝ) (h : NodeEquations V) : term324 realArithmetic V = V 324 := by
  rw [term324]
  have hh := h 324 (.constant (24:ℚ)) gate324
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
end Smale7.C07
