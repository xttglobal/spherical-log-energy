/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations192
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term325 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term324 A v)
private theorem gate325 : checkedNodeGate 325 (.mul 276 324) = true := by decide +kernel
theorem term325_correct (V : ℕ → ℝ) (h : NodeEquations V) : term325 realArithmetic V = V 325 := by
  rw [term325,term276_correct V h,term324_correct V h]
  exact (h 325 (.mul 276 324) gate325).symm
def term326 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term325 A v) (term319 A v)
private theorem gate326 : checkedNodeGate 326 (.mul 325 319) = true := by decide +kernel
theorem term326_correct (V : ℕ → ℝ) (h : NodeEquations V) : term326 realArithmetic V = V 326 := by
  rw [term326,term325_correct V h,term319_correct V h]
  exact (h 326 (.mul 325 319) gate326).symm
def term327 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term326 A v) (v 60)
private theorem gate327 : checkedNodeGate 327 (.mul 326 60) = true := by decide +kernel
theorem term327_correct (V : ℕ → ℝ) (h : NodeEquations V) : term327 realArithmetic V = V 327 := by
  rw [term327,term326_correct V h]
  exact (h 327 (.mul 326 60) gate327).symm
def term328 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term312 A v) (term323 A v)
private theorem gate328 : checkedNodeGate 328 (.add 312 323) = true := by decide +kernel
theorem term328_correct (V : ℕ → ℝ) (h : NodeEquations V) : term328 realArithmetic V = V 328 := by
  rw [term328,term312_correct V h,term323_correct V h]
  exact (h 328 (.add 312 323) gate328).symm
def term329 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term323 A v) (term324 A v)
private theorem gate329 : checkedNodeGate 329 (.mul 323 324) = true := by decide +kernel
theorem term329_correct (V : ℕ → ℝ) (h : NodeEquations V) : term329 realArithmetic V = V 329 := by
  rw [term329,term323_correct V h,term324_correct V h]
  exact (h 329 (.mul 323 324) gate329).symm
def term330 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term314 A v) (term329 A v)
private theorem gate330 : checkedNodeGate 330 (.add 314 329) = true := by decide +kernel
theorem term330_correct (V : ℕ → ℝ) (h : NodeEquations V) : term330 realArithmetic V = V 330 := by
  rw [term330,term314_correct V h,term329_correct V h]
  exact (h 330 (.add 314 329) gate330).symm
def term331 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term319 A v) (term324 A v)
private theorem gate331 : checkedNodeGate 331 (.mul 319 324) = true := by decide +kernel
theorem term331_correct (V : ℕ → ℝ) (h : NodeEquations V) : term331 realArithmetic V = V 331 := by
  rw [term331,term319_correct V h,term324_correct V h]
  exact (h 331 (.mul 319 324) gate331).symm
def term332 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term331 A v) (v 60)
private theorem gate332 : checkedNodeGate 332 (.mul 331 60) = true := by decide +kernel
theorem term332_correct (V : ℕ → ℝ) (h : NodeEquations V) : term332 realArithmetic V = V 332 := by
  rw [term332,term331_correct V h]
  exact (h 332 (.mul 331 60) gate332).symm
def term333 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term317 A v) (term332 A v)
private theorem gate333 : checkedNodeGate 333 (.add 317 332) = true := by decide +kernel
theorem term333_correct (V : ℕ → ℝ) (h : NodeEquations V) : term333 realArithmetic V = V 333 := by
  rw [term333,term317_correct V h,term332_correct V h]
  exact (h 333 (.add 317 332) gate333).symm
def term334 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term318 A v) (term268 A v)
private theorem gate334 : checkedNodeGate 334 (.mul 318 268) = true := by decide +kernel
theorem term334_correct (V : ℕ → ℝ) (h : NodeEquations V) : term334 realArithmetic V = V 334 := by
  rw [term334,term318_correct V h,term268_correct V h]
  exact (h 334 (.mul 318 268) gate334).symm
def term335 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term334 A v) (v 35)
private theorem gate335 : checkedNodeGate 335 (.mul 334 35) = true := by decide +kernel
theorem term335_correct (V : ℕ → ℝ) (h : NodeEquations V) : term335 realArithmetic V = V 335 := by
  rw [term335,term334_correct V h]
  exact (h 335 (.mul 334 35) gate335).symm
def term336 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 49) (term271 A v)
private theorem gate336 : checkedNodeGate 336 (.add 49 271) = true := by decide +kernel
theorem term336_correct (V : ℕ → ℝ) (h : NodeEquations V) : term336 realArithmetic V = V 336 := by
  rw [term336,term271_correct V h]
  exact (h 336 (.add 49 271) gate336).symm
def term337 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term336 A v)
private theorem gate337 : checkedNodeGate 337 (.mul 265 336) = true := by decide +kernel
theorem term337_correct (V : ℕ → ℝ) (h : NodeEquations V) : term337 realArithmetic V = V 337 := by
  rw [term337,term265_correct V h,term336_correct V h]
  exact (h 337 (.mul 265 336) gate337).symm
def term338 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term337 A v) (term270 A v)
private theorem gate338 : checkedNodeGate 338 (.add 337 270) = true := by decide +kernel
theorem term338_correct (V : ℕ → ℝ) (h : NodeEquations V) : term338 realArithmetic V = V 338 := by
  rw [term338,term337_correct V h,term270_correct V h]
  exact (h 338 (.add 337 270) gate338).symm
def term339 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term335 A v) (term338 A v)
private theorem gate339 : checkedNodeGate 339 (.mul 335 338) = true := by decide +kernel
theorem term339_correct (V : ℕ → ℝ) (h : NodeEquations V) : term339 realArithmetic V = V 339 := by
  rw [term339,term335_correct V h,term338_correct V h]
  exact (h 339 (.mul 335 338) gate339).symm
def term340 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 30
private theorem gate340 : checkedNodeGate 340 (.constant (30:ℚ)) = true := by decide +kernel
theorem term340_correct (V : ℕ → ℝ) (h : NodeEquations V) : term340 realArithmetic V = V 340 := by
  rw [term340]
  have hh := h 340 (.constant (30:ℚ)) gate340
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term341 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term340 A v)
private theorem gate341 : checkedNodeGate 341 (.mul 276 340) = true := by decide +kernel
theorem term341_correct (V : ℕ → ℝ) (h : NodeEquations V) : term341 realArithmetic V = V 341 := by
  rw [term341,term276_correct V h,term340_correct V h]
  exact (h 341 (.mul 276 340) gate341).symm
def term342 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term341 A v) (term335 A v)
private theorem gate342 : checkedNodeGate 342 (.mul 341 335) = true := by decide +kernel
theorem term342_correct (V : ℕ → ℝ) (h : NodeEquations V) : term342 realArithmetic V = V 342 := by
  rw [term342,term341_correct V h,term335_correct V h]
  exact (h 342 (.mul 341 335) gate342).symm
def term343 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term342 A v) (v 61)
private theorem gate343 : checkedNodeGate 343 (.mul 342 61) = true := by decide +kernel
theorem term343_correct (V : ℕ → ℝ) (h : NodeEquations V) : term343 realArithmetic V = V 343 := by
  rw [term343,term342_correct V h]
  exact (h 343 (.mul 342 61) gate343).symm
def term344 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term328 A v) (term339 A v)
private theorem gate344 : checkedNodeGate 344 (.add 328 339) = true := by decide +kernel
theorem term344_correct (V : ℕ → ℝ) (h : NodeEquations V) : term344 realArithmetic V = V 344 := by
  rw [term344,term328_correct V h,term339_correct V h]
  exact (h 344 (.add 328 339) gate344).symm
def term345 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term339 A v) (term340 A v)
private theorem gate345 : checkedNodeGate 345 (.mul 339 340) = true := by decide +kernel
theorem term345_correct (V : ℕ → ℝ) (h : NodeEquations V) : term345 realArithmetic V = V 345 := by
  rw [term345,term339_correct V h,term340_correct V h]
  exact (h 345 (.mul 339 340) gate345).symm
def term346 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term330 A v) (term345 A v)
private theorem gate346 : checkedNodeGate 346 (.add 330 345) = true := by decide +kernel
theorem term346_correct (V : ℕ → ℝ) (h : NodeEquations V) : term346 realArithmetic V = V 346 := by
  rw [term346,term330_correct V h,term345_correct V h]
  exact (h 346 (.add 330 345) gate346).symm
def term347 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term335 A v) (term340 A v)
private theorem gate347 : checkedNodeGate 347 (.mul 335 340) = true := by decide +kernel
theorem term347_correct (V : ℕ → ℝ) (h : NodeEquations V) : term347 realArithmetic V = V 347 := by
  rw [term347,term335_correct V h,term340_correct V h]
  exact (h 347 (.mul 335 340) gate347).symm
def term348 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term347 A v) (v 61)
private theorem gate348 : checkedNodeGate 348 (.mul 347 61) = true := by decide +kernel
theorem term348_correct (V : ℕ → ℝ) (h : NodeEquations V) : term348 realArithmetic V = V 348 := by
  rw [term348,term347_correct V h]
  exact (h 348 (.mul 347 61) gate348).symm
def term349 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term333 A v) (term348 A v)
private theorem gate349 : checkedNodeGate 349 (.add 333 348) = true := by decide +kernel
theorem term349_correct (V : ℕ → ℝ) (h : NodeEquations V) : term349 realArithmetic V = V 349 := by
  rw [term349,term333_correct V h,term348_correct V h]
  exact (h 349 (.add 333 348) gate349).symm
def term350 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term334 A v) (term268 A v)
private theorem gate350 : checkedNodeGate 350 (.mul 334 268) = true := by decide +kernel
theorem term350_correct (V : ℕ → ℝ) (h : NodeEquations V) : term350 realArithmetic V = V 350 := by
  rw [term350,term334_correct V h,term268_correct V h]
  exact (h 350 (.mul 334 268) gate350).symm
def term351 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term350 A v) (v 36)
private theorem gate351 : checkedNodeGate 351 (.mul 350 36) = true := by decide +kernel
theorem term351_correct (V : ℕ → ℝ) (h : NodeEquations V) : term351 realArithmetic V = V 351 := by
  rw [term351,term350_correct V h]
  exact (h 351 (.mul 350 36) gate351).symm
def term352 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 50) (term288 A v)
private theorem gate352 : checkedNodeGate 352 (.add 50 288) = true := by decide +kernel
theorem term352_correct (V : ℕ → ℝ) (h : NodeEquations V) : term352 realArithmetic V = V 352 := by
  rw [term352,term288_correct V h]
  exact (h 352 (.add 50 288) gate352).symm
def term353 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term352 A v)
private theorem gate353 : checkedNodeGate 353 (.mul 265 352) = true := by decide +kernel
theorem term353_correct (V : ℕ → ℝ) (h : NodeEquations V) : term353 realArithmetic V = V 353 := by
  rw [term353,term265_correct V h,term352_correct V h]
  exact (h 353 (.mul 265 352) gate353).symm
def term354 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term353 A v) (term95 A v)
private theorem gate354 : checkedNodeGate 354 (.add 353 95) = true := by decide +kernel
theorem term354_correct (V : ℕ → ℝ) (h : NodeEquations V) : term354 realArithmetic V = V 354 := by
  rw [term354,term353_correct V h,term95_correct V h]
  exact (h 354 (.add 353 95) gate354).symm
def term355 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term351 A v) (term354 A v)
private theorem gate355 : checkedNodeGate 355 (.mul 351 354) = true := by decide +kernel
theorem term355_correct (V : ℕ → ℝ) (h : NodeEquations V) : term355 realArithmetic V = V 355 := by
  rw [term355,term351_correct V h,term354_correct V h]
  exact (h 355 (.mul 351 354) gate355).symm
def term356 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 36
private theorem gate356 : checkedNodeGate 356 (.constant (36:ℚ)) = true := by decide +kernel
theorem term356_correct (V : ℕ → ℝ) (h : NodeEquations V) : term356 realArithmetic V = V 356 := by
  rw [term356]
  have hh := h 356 (.constant (36:ℚ)) gate356
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term357 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term356 A v)
private theorem gate357 : checkedNodeGate 357 (.mul 276 356) = true := by decide +kernel
theorem term357_correct (V : ℕ → ℝ) (h : NodeEquations V) : term357 realArithmetic V = V 357 := by
  rw [term357,term276_correct V h,term356_correct V h]
  exact (h 357 (.mul 276 356) gate357).symm
def term358 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term357 A v) (term351 A v)
private theorem gate358 : checkedNodeGate 358 (.mul 357 351) = true := by decide +kernel
theorem term358_correct (V : ℕ → ℝ) (h : NodeEquations V) : term358 realArithmetic V = V 358 := by
  rw [term358,term357_correct V h,term351_correct V h]
  exact (h 358 (.mul 357 351) gate358).symm
def term359 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term358 A v) (v 62)
private theorem gate359 : checkedNodeGate 359 (.mul 358 62) = true := by decide +kernel
theorem term359_correct (V : ℕ → ℝ) (h : NodeEquations V) : term359 realArithmetic V = V 359 := by
  rw [term359,term358_correct V h]
  exact (h 359 (.mul 358 62) gate359).symm
def term360 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term344 A v) (term355 A v)
private theorem gate360 : checkedNodeGate 360 (.add 344 355) = true := by decide +kernel
theorem term360_correct (V : ℕ → ℝ) (h : NodeEquations V) : term360 realArithmetic V = V 360 := by
  rw [term360,term344_correct V h,term355_correct V h]
  exact (h 360 (.add 344 355) gate360).symm
def term361 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term355 A v) (term356 A v)
private theorem gate361 : checkedNodeGate 361 (.mul 355 356) = true := by decide +kernel
theorem term361_correct (V : ℕ → ℝ) (h : NodeEquations V) : term361 realArithmetic V = V 361 := by
  rw [term361,term355_correct V h,term356_correct V h]
  exact (h 361 (.mul 355 356) gate361).symm
def term362 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term346 A v) (term361 A v)
private theorem gate362 : checkedNodeGate 362 (.add 346 361) = true := by decide +kernel
theorem term362_correct (V : ℕ → ℝ) (h : NodeEquations V) : term362 realArithmetic V = V 362 := by
  rw [term362,term346_correct V h,term361_correct V h]
  exact (h 362 (.add 346 361) gate362).symm
def term363 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term351 A v) (term356 A v)
private theorem gate363 : checkedNodeGate 363 (.mul 351 356) = true := by decide +kernel
theorem term363_correct (V : ℕ → ℝ) (h : NodeEquations V) : term363 realArithmetic V = V 363 := by
  rw [term363,term351_correct V h,term356_correct V h]
  exact (h 363 (.mul 351 356) gate363).symm
def term364 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term363 A v) (v 62)
private theorem gate364 : checkedNodeGate 364 (.mul 363 62) = true := by decide +kernel
theorem term364_correct (V : ℕ → ℝ) (h : NodeEquations V) : term364 realArithmetic V = V 364 := by
  rw [term364,term363_correct V h]
  exact (h 364 (.mul 363 62) gate364).symm
def term365 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term349 A v) (term364 A v)
private theorem gate365 : checkedNodeGate 365 (.add 349 364) = true := by decide +kernel
theorem term365_correct (V : ℕ → ℝ) (h : NodeEquations V) : term365 realArithmetic V = V 365 := by
  rw [term365,term349_correct V h,term364_correct V h]
  exact (h 365 (.add 349 364) gate365).symm
def term366 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term350 A v) (term268 A v)
private theorem gate366 : checkedNodeGate 366 (.mul 350 268) = true := by decide +kernel
theorem term366_correct (V : ℕ → ℝ) (h : NodeEquations V) : term366 realArithmetic V = V 366 := by
  rw [term366,term350_correct V h,term268_correct V h]
  exact (h 366 (.mul 350 268) gate366).symm
def term367 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term366 A v) (v 37)
private theorem gate367 : checkedNodeGate 367 (.mul 366 37) = true := by decide +kernel
theorem term367_correct (V : ℕ → ℝ) (h : NodeEquations V) : term367 realArithmetic V = V 367 := by
  rw [term367,term366_correct V h]
  exact (h 367 (.mul 366 37) gate367).symm
def term368 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 51) (term271 A v)
private theorem gate368 : checkedNodeGate 368 (.add 51 271) = true := by decide +kernel
theorem term368_correct (V : ℕ → ℝ) (h : NodeEquations V) : term368 realArithmetic V = V 368 := by
  rw [term368,term271_correct V h]
  exact (h 368 (.add 51 271) gate368).symm
def term369 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term368 A v)
private theorem gate369 : checkedNodeGate 369 (.mul 265 368) = true := by decide +kernel
theorem term369_correct (V : ℕ → ℝ) (h : NodeEquations V) : term369 realArithmetic V = V 369 := by
  rw [term369,term265_correct V h,term368_correct V h]
  exact (h 369 (.mul 265 368) gate369).symm
def term370 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term369 A v) (term270 A v)
private theorem gate370 : checkedNodeGate 370 (.add 369 270) = true := by decide +kernel
theorem term370_correct (V : ℕ → ℝ) (h : NodeEquations V) : term370 realArithmetic V = V 370 := by
  rw [term370,term369_correct V h,term270_correct V h]
  exact (h 370 (.add 369 270) gate370).symm
def term371 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term367 A v) (term370 A v)
private theorem gate371 : checkedNodeGate 371 (.mul 367 370) = true := by decide +kernel
theorem term371_correct (V : ℕ → ℝ) (h : NodeEquations V) : term371 realArithmetic V = V 371 := by
  rw [term371,term367_correct V h,term370_correct V h]
  exact (h 371 (.mul 367 370) gate371).symm
def term372 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 42
private theorem gate372 : checkedNodeGate 372 (.constant (42:ℚ)) = true := by decide +kernel
theorem term372_correct (V : ℕ → ℝ) (h : NodeEquations V) : term372 realArithmetic V = V 372 := by
  rw [term372]
  have hh := h 372 (.constant (42:ℚ)) gate372
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term373 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term276 A v) (term372 A v)
private theorem gate373 : checkedNodeGate 373 (.mul 276 372) = true := by decide +kernel
theorem term373_correct (V : ℕ → ℝ) (h : NodeEquations V) : term373 realArithmetic V = V 373 := by
  rw [term373,term276_correct V h,term372_correct V h]
  exact (h 373 (.mul 276 372) gate373).symm
def term374 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term373 A v) (term367 A v)
private theorem gate374 : checkedNodeGate 374 (.mul 373 367) = true := by decide +kernel
theorem term374_correct (V : ℕ → ℝ) (h : NodeEquations V) : term374 realArithmetic V = V 374 := by
  rw [term374,term373_correct V h,term367_correct V h]
  exact (h 374 (.mul 373 367) gate374).symm
def term375 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term374 A v) (v 63)
private theorem gate375 : checkedNodeGate 375 (.mul 374 63) = true := by decide +kernel
theorem term375_correct (V : ℕ → ℝ) (h : NodeEquations V) : term375 realArithmetic V = V 375 := by
  rw [term375,term374_correct V h]
  exact (h 375 (.mul 374 63) gate375).symm
def term376 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term360 A v) (term371 A v)
private theorem gate376 : checkedNodeGate 376 (.add 360 371) = true := by decide +kernel
theorem term376_correct (V : ℕ → ℝ) (h : NodeEquations V) : term376 realArithmetic V = V 376 := by
  rw [term376,term360_correct V h,term371_correct V h]
  exact (h 376 (.add 360 371) gate376).symm
def term377 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term371 A v) (term372 A v)
private theorem gate377 : checkedNodeGate 377 (.mul 371 372) = true := by decide +kernel
theorem term377_correct (V : ℕ → ℝ) (h : NodeEquations V) : term377 realArithmetic V = V 377 := by
  rw [term377,term371_correct V h,term372_correct V h]
  exact (h 377 (.mul 371 372) gate377).symm
def term378 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term362 A v) (term377 A v)
private theorem gate378 : checkedNodeGate 378 (.add 362 377) = true := by decide +kernel
theorem term378_correct (V : ℕ → ℝ) (h : NodeEquations V) : term378 realArithmetic V = V 378 := by
  rw [term378,term362_correct V h,term377_correct V h]
  exact (h 378 (.add 362 377) gate378).symm
def term379 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term367 A v) (term372 A v)
private theorem gate379 : checkedNodeGate 379 (.mul 367 372) = true := by decide +kernel
theorem term379_correct (V : ℕ → ℝ) (h : NodeEquations V) : term379 realArithmetic V = V 379 := by
  rw [term379,term367_correct V h,term372_correct V h]
  exact (h 379 (.mul 367 372) gate379).symm
def term380 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term379 A v) (v 63)
private theorem gate380 : checkedNodeGate 380 (.mul 379 63) = true := by decide +kernel
theorem term380_correct (V : ℕ → ℝ) (h : NodeEquations V) : term380 realArithmetic V = V 380 := by
  rw [term380,term379_correct V h]
  exact (h 380 (.mul 379 63) gate380).symm
def term381 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term365 A v) (term380 A v)
private theorem gate381 : checkedNodeGate 381 (.add 365 380) = true := by decide +kernel
theorem term381_correct (V : ℕ → ℝ) (h : NodeEquations V) : term381 realArithmetic V = V 381 := by
  rw [term381,term365_correct V h,term380_correct V h]
  exact (h 381 (.add 365 380) gate381).symm
def term382 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term366 A v) (term268 A v)
private theorem gate382 : checkedNodeGate 382 (.mul 366 268) = true := by decide +kernel
theorem term382_correct (V : ℕ → ℝ) (h : NodeEquations V) : term382 realArithmetic V = V 382 := by
  rw [term382,term366_correct V h,term268_correct V h]
  exact (h 382 (.mul 366 268) gate382).symm
def term383 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term382 A v) (v 38)
private theorem gate383 : checkedNodeGate 383 (.mul 382 38) = true := by decide +kernel
theorem term383_correct (V : ℕ → ℝ) (h : NodeEquations V) : term383 realArithmetic V = V 383 := by
  rw [term383,term382_correct V h]
  exact (h 383 (.mul 382 38) gate383).symm
def term384 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (v 52) (term288 A v)
private theorem gate384 : checkedNodeGate 384 (.add 52 288) = true := by decide +kernel
theorem term384_correct (V : ℕ → ℝ) (h : NodeEquations V) : term384 realArithmetic V = V 384 := by
  rw [term384,term288_correct V h]
  exact (h 384 (.add 52 288) gate384).symm
def term385 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term265 A v) (term384 A v)
private theorem gate385 : checkedNodeGate 385 (.mul 265 384) = true := by decide +kernel
theorem term385_correct (V : ℕ → ℝ) (h : NodeEquations V) : term385 realArithmetic V = V 385 := by
  rw [term385,term265_correct V h,term384_correct V h]
  exact (h 385 (.mul 265 384) gate385).symm
def term386 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term385 A v) (term95 A v)
private theorem gate386 : checkedNodeGate 386 (.add 385 95) = true := by decide +kernel
theorem term386_correct (V : ℕ → ℝ) (h : NodeEquations V) : term386 realArithmetic V = V 386 := by
  rw [term386,term385_correct V h,term95_correct V h]
  exact (h 386 (.add 385 95) gate386).symm
def term387 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term383 A v) (term386 A v)
private theorem gate387 : checkedNodeGate 387 (.mul 383 386) = true := by decide +kernel
theorem term387_correct (V : ℕ → ℝ) (h : NodeEquations V) : term387 realArithmetic V = V 387 := by
  rw [term387,term383_correct V h,term386_correct V h]
  exact (h 387 (.mul 383 386) gate387).symm
def term388 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 48
private theorem gate388 : checkedNodeGate 388 (.constant (48:ℚ)) = true := by decide +kernel
theorem term388_correct (V : ℕ → ℝ) (h : NodeEquations V) : term388 realArithmetic V = V 388 := by
  rw [term388]
  have hh := h 388 (.constant (48:ℚ)) gate388
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
end Smale7.C07
