/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale7.DifferentiatedProgram

namespace Smale7.C07

theorem wellFormed_append (p q : ExpressionProgram) (start : Nat) :
    wellFormed (p++q) start = (wellFormed p start && wellFormed q (start+p.length)) := by
  induction p generalizing start with
  | nil => simp [wellFormed]
  | cons e p ih => simp [wellFormed,ih,Bool.and_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

structure ProgramBlock (start stop : Nat) where
  code : Program
  next_eq : start+code.length = stop
  valid : wellFormed (code.map Instruction.toExpression) start = true

def ProgramBlock.append {a b c : Nat} (p : ProgramBlock a b) (q : ProgramBlock b c) :
    ProgramBlock a c where
  code := p.code++q.code
  next_eq := by rw [List.length_append,← Nat.add_assoc,p.next_eq,q.next_eq]
  valid := by rw [List.map_append,wellFormed_append,List.length_map,p.next_eq,p.valid,q.valid] <;> rfl

end Smale7.C07
