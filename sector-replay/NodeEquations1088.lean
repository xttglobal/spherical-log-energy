/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeEquations1024
namespace Smale7.C07
open SphericalLogEnergy.Sector
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def term1157 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1156 A v) (term126 A v)
private theorem gate1157 : checkedNodeGate 1157 (.mul 1156 126) = true := by decide +kernel
theorem term1157_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1157 realArithmetic V = V 1157 := by
  rw [term1157,term1156_correct V h,term126_correct V h]
  exact (h 1157 (.mul 1156 126) gate1157).symm
def term1158 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1157 A v) (term847 A v)
private theorem gate1158 : checkedNodeGate 1158 (.mul 1157 847) = true := by decide +kernel
theorem term1158_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1158 realArithmetic V = V 1158 := by
  rw [term1158,term1157_correct V h,term847_correct V h]
  exact (h 1158 (.mul 1157 847) gate1158).symm
def term1159 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1152 A v) (term1158 A v)
private theorem gate1159 : checkedNodeGate 1159 (.add 1152 1158) = true := by decide +kernel
theorem term1159_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1159 realArithmetic V = V 1159 := by
  rw [term1159,term1152_correct V h,term1158_correct V h]
  exact (h 1159 (.add 1152 1158) gate1159).symm
def term1160 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term832 A v)
private theorem gate1160 : checkedNodeGate 1160 (.mul 451 832) = true := by decide +kernel
theorem term1160_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1160 realArithmetic V = V 1160 := by
  rw [term1160,term451_correct V h,term832_correct V h]
  exact (h 1160 (.mul 451 832) gate1160).symm
def term1161 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1160 A v) (term323 A v)
private theorem gate1161 : checkedNodeGate 1161 (.mul 1160 323) = true := by decide +kernel
theorem term1161_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1161 realArithmetic V = V 1161 := by
  rw [term1161,term1160_correct V h,term323_correct V h]
  exact (h 1161 (.mul 1160 323) gate1161).symm
def term1162 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term327 A v)
private theorem gate1162 : checkedNodeGate 1162 (.mul 455 327) = true := by decide +kernel
theorem term1162_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1162 realArithmetic V = V 1162 := by
  rw [term1162,term455_correct V h,term327_correct V h]
  exact (h 1162 (.mul 455 327) gate1162).symm
def term1163 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1161 A v) (term1162 A v)
private theorem gate1163 : checkedNodeGate 1163 (.add 1161 1162) = true := by decide +kernel
theorem term1163_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1163 realArithmetic V = V 1163 := by
  rw [term1163,term1161_correct V h,term1162_correct V h]
  exact (h 1163 (.add 1161 1162) gate1163).symm
def term1164 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1163 A v) (term126 A v)
private theorem gate1164 : checkedNodeGate 1164 (.mul 1163 126) = true := by decide +kernel
theorem term1164_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1164 realArithmetic V = V 1164 := by
  rw [term1164,term1163_correct V h,term126_correct V h]
  exact (h 1164 (.mul 1163 126) gate1164).symm
def term1165 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1164 A v) (term856 A v)
private theorem gate1165 : checkedNodeGate 1165 (.mul 1164 856) = true := by decide +kernel
theorem term1165_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1165 realArithmetic V = V 1165 := by
  rw [term1165,term1164_correct V h,term856_correct V h]
  exact (h 1165 (.mul 1164 856) gate1165).symm
def term1166 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1159 A v) (term1165 A v)
private theorem gate1166 : checkedNodeGate 1166 (.add 1159 1165) = true := by decide +kernel
theorem term1166_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1166 realArithmetic V = V 1166 := by
  rw [term1166,term1159_correct V h,term1165_correct V h]
  exact (h 1166 (.add 1159 1165) gate1166).symm
def term1167 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term986 A v)
private theorem gate1167 : checkedNodeGate 1167 (.mul 451 986) = true := by decide +kernel
theorem term1167_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1167 realArithmetic V = V 1167 := by
  rw [term1167,term451_correct V h,term986_correct V h]
  exact (h 1167 (.mul 451 986) gate1167).symm
def term1168 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1167 A v) (term339 A v)
private theorem gate1168 : checkedNodeGate 1168 (.mul 1167 339) = true := by decide +kernel
theorem term1168_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1168 realArithmetic V = V 1168 := by
  rw [term1168,term1167_correct V h,term339_correct V h]
  exact (h 1168 (.mul 1167 339) gate1168).symm
def term1169 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term343 A v)
private theorem gate1169 : checkedNodeGate 1169 (.mul 455 343) = true := by decide +kernel
theorem term1169_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1169 realArithmetic V = V 1169 := by
  rw [term1169,term455_correct V h,term343_correct V h]
  exact (h 1169 (.mul 455 343) gate1169).symm
def term1170 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1168 A v) (term1169 A v)
private theorem gate1170 : checkedNodeGate 1170 (.add 1168 1169) = true := by decide +kernel
theorem term1170_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1170 realArithmetic V = V 1170 := by
  rw [term1170,term1168_correct V h,term1169_correct V h]
  exact (h 1170 (.add 1168 1169) gate1170).symm
def term1171 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1170 A v) (term126 A v)
private theorem gate1171 : checkedNodeGate 1171 (.mul 1170 126) = true := by decide +kernel
theorem term1171_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1171 realArithmetic V = V 1171 := by
  rw [term1171,term1170_correct V h,term126_correct V h]
  exact (h 1171 (.mul 1170 126) gate1171).symm
def term1172 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1171 A v) (term928 A v)
private theorem gate1172 : checkedNodeGate 1172 (.mul 1171 928) = true := by decide +kernel
theorem term1172_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1172 realArithmetic V = V 1172 := by
  rw [term1172,term1171_correct V h,term928_correct V h]
  exact (h 1172 (.mul 1171 928) gate1172).symm
def term1173 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1166 A v) (term1172 A v)
private theorem gate1173 : checkedNodeGate 1173 (.add 1166 1172) = true := by decide +kernel
theorem term1173_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1173 realArithmetic V = V 1173 := by
  rw [term1173,term1166_correct V h,term1172_correct V h]
  exact (h 1173 (.add 1166 1172) gate1173).symm
def term1174 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term921 A v)
private theorem gate1174 : checkedNodeGate 1174 (.mul 451 921) = true := by decide +kernel
theorem term1174_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1174 realArithmetic V = V 1174 := by
  rw [term1174,term451_correct V h,term921_correct V h]
  exact (h 1174 (.mul 451 921) gate1174).symm
def term1175 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1174 A v) (term355 A v)
private theorem gate1175 : checkedNodeGate 1175 (.mul 1174 355) = true := by decide +kernel
theorem term1175_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1175 realArithmetic V = V 1175 := by
  rw [term1175,term1174_correct V h,term355_correct V h]
  exact (h 1175 (.mul 1174 355) gate1175).symm
def term1176 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term359 A v)
private theorem gate1176 : checkedNodeGate 1176 (.mul 455 359) = true := by decide +kernel
theorem term1176_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1176 realArithmetic V = V 1176 := by
  rw [term1176,term455_correct V h,term359_correct V h]
  exact (h 1176 (.mul 455 359) gate1176).symm
def term1177 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1175 A v) (term1176 A v)
private theorem gate1177 : checkedNodeGate 1177 (.add 1175 1176) = true := by decide +kernel
theorem term1177_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1177 realArithmetic V = V 1177 := by
  rw [term1177,term1175_correct V h,term1176_correct V h]
  exact (h 1177 (.add 1175 1176) gate1177).symm
def term1178 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1177 A v) (term126 A v)
private theorem gate1178 : checkedNodeGate 1178 (.mul 1177 126) = true := by decide +kernel
theorem term1178_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1178 realArithmetic V = V 1178 := by
  rw [term1178,term1177_correct V h,term126_correct V h]
  exact (h 1178 (.mul 1177 126) gate1178).symm
def term1179 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1178 A v) (term937 A v)
private theorem gate1179 : checkedNodeGate 1179 (.mul 1178 937) = true := by decide +kernel
theorem term1179_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1179 realArithmetic V = V 1179 := by
  rw [term1179,term1178_correct V h,term937_correct V h]
  exact (h 1179 (.mul 1178 937) gate1179).symm
def term1180 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1173 A v) (term1179 A v)
private theorem gate1180 : checkedNodeGate 1180 (.add 1173 1179) = true := by decide +kernel
theorem term1180_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1180 realArithmetic V = V 1180 := by
  rw [term1180,term1173_correct V h,term1179_correct V h]
  exact (h 1180 (.add 1173 1179) gate1180).symm
def term1181 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 3024
private theorem gate1181 : checkedNodeGate 1181 (.constant (3024:ℚ)) = true := by decide +kernel
theorem term1181_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1181 realArithmetic V = V 1181 := by
  rw [term1181]
  have hh := h 1181 (.constant (3024:ℚ)) gate1181
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1182 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term1181 A v)
private theorem gate1182 : checkedNodeGate 1182 (.mul 451 1181) = true := by decide +kernel
theorem term1182_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1182 realArithmetic V = V 1182 := by
  rw [term1182,term451_correct V h,term1181_correct V h]
  exact (h 1182 (.mul 451 1181) gate1182).symm
def term1183 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1182 A v) (term371 A v)
private theorem gate1183 : checkedNodeGate 1183 (.mul 1182 371) = true := by decide +kernel
theorem term1183_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1183 realArithmetic V = V 1183 := by
  rw [term1183,term1182_correct V h,term371_correct V h]
  exact (h 1183 (.mul 1182 371) gate1183).symm
def term1184 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term375 A v)
private theorem gate1184 : checkedNodeGate 1184 (.mul 455 375) = true := by decide +kernel
theorem term1184_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1184 realArithmetic V = V 1184 := by
  rw [term1184,term455_correct V h,term375_correct V h]
  exact (h 1184 (.mul 455 375) gate1184).symm
def term1185 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1183 A v) (term1184 A v)
private theorem gate1185 : checkedNodeGate 1185 (.add 1183 1184) = true := by decide +kernel
theorem term1185_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1185 realArithmetic V = V 1185 := by
  rw [term1185,term1183_correct V h,term1184_correct V h]
  exact (h 1185 (.add 1183 1184) gate1185).symm
def term1186 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1185 A v) (term126 A v)
private theorem gate1186 : checkedNodeGate 1186 (.mul 1185 126) = true := by decide +kernel
theorem term1186_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1186 realArithmetic V = V 1186 := by
  rw [term1186,term1185_correct V h,term126_correct V h]
  exact (h 1186 (.mul 1185 126) gate1186).symm
def term1187 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1186 A v) (term1017 A v)
private theorem gate1187 : checkedNodeGate 1187 (.mul 1186 1017) = true := by decide +kernel
theorem term1187_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1187 realArithmetic V = V 1187 := by
  rw [term1187,term1186_correct V h,term1017_correct V h]
  exact (h 1187 (.mul 1186 1017) gate1187).symm
def term1188 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1180 A v) (term1187 A v)
private theorem gate1188 : checkedNodeGate 1188 (.add 1180 1187) = true := by decide +kernel
theorem term1188_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1188 realArithmetic V = V 1188 := by
  rw [term1188,term1180_correct V h,term1187_correct V h]
  exact (h 1188 (.add 1180 1187) gate1188).symm
def term1189 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 3456
private theorem gate1189 : checkedNodeGate 1189 (.constant (3456:ℚ)) = true := by decide +kernel
theorem term1189_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1189 realArithmetic V = V 1189 := by
  rw [term1189]
  have hh := h 1189 (.constant (3456:ℚ)) gate1189
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1190 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term1189 A v)
private theorem gate1190 : checkedNodeGate 1190 (.mul 451 1189) = true := by decide +kernel
theorem term1190_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1190 realArithmetic V = V 1190 := by
  rw [term1190,term451_correct V h,term1189_correct V h]
  exact (h 1190 (.mul 451 1189) gate1190).symm
def term1191 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1190 A v) (term387 A v)
private theorem gate1191 : checkedNodeGate 1191 (.mul 1190 387) = true := by decide +kernel
theorem term1191_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1191 realArithmetic V = V 1191 := by
  rw [term1191,term1190_correct V h,term387_correct V h]
  exact (h 1191 (.mul 1190 387) gate1191).symm
def term1192 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term391 A v)
private theorem gate1192 : checkedNodeGate 1192 (.mul 455 391) = true := by decide +kernel
theorem term1192_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1192 realArithmetic V = V 1192 := by
  rw [term1192,term455_correct V h,term391_correct V h]
  exact (h 1192 (.mul 455 391) gate1192).symm
def term1193 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1191 A v) (term1192 A v)
private theorem gate1193 : checkedNodeGate 1193 (.add 1191 1192) = true := by decide +kernel
theorem term1193_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1193 realArithmetic V = V 1193 := by
  rw [term1193,term1191_correct V h,term1192_correct V h]
  exact (h 1193 (.add 1191 1192) gate1193).symm
def term1194 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1193 A v) (term126 A v)
private theorem gate1194 : checkedNodeGate 1194 (.mul 1193 126) = true := by decide +kernel
theorem term1194_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1194 realArithmetic V = V 1194 := by
  rw [term1194,term1193_correct V h,term126_correct V h]
  exact (h 1194 (.mul 1193 126) gate1194).symm
def term1195 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1194 A v) (term1026 A v)
private theorem gate1195 : checkedNodeGate 1195 (.mul 1194 1026) = true := by decide +kernel
theorem term1195_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1195 realArithmetic V = V 1195 := by
  rw [term1195,term1194_correct V h,term1026_correct V h]
  exact (h 1195 (.mul 1194 1026) gate1195).symm
def term1196 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1188 A v) (term1195 A v)
private theorem gate1196 : checkedNodeGate 1196 (.add 1188 1195) = true := by decide +kernel
theorem term1196_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1196 realArithmetic V = V 1196 := by
  rw [term1196,term1188_correct V h,term1195_correct V h]
  exact (h 1196 (.add 1188 1195) gate1196).symm
def term1197 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 3888
private theorem gate1197 : checkedNodeGate 1197 (.constant (3888:ℚ)) = true := by decide +kernel
theorem term1197_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1197 realArithmetic V = V 1197 := by
  rw [term1197]
  have hh := h 1197 (.constant (3888:ℚ)) gate1197
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1198 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term1197 A v)
private theorem gate1198 : checkedNodeGate 1198 (.mul 451 1197) = true := by decide +kernel
theorem term1198_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1198 realArithmetic V = V 1198 := by
  rw [term1198,term451_correct V h,term1197_correct V h]
  exact (h 1198 (.mul 451 1197) gate1198).symm
def term1199 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1198 A v) (term403 A v)
private theorem gate1199 : checkedNodeGate 1199 (.mul 1198 403) = true := by decide +kernel
theorem term1199_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1199 realArithmetic V = V 1199 := by
  rw [term1199,term1198_correct V h,term403_correct V h]
  exact (h 1199 (.mul 1198 403) gate1199).symm
def term1200 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term407 A v)
private theorem gate1200 : checkedNodeGate 1200 (.mul 455 407) = true := by decide +kernel
theorem term1200_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1200 realArithmetic V = V 1200 := by
  rw [term1200,term455_correct V h,term407_correct V h]
  exact (h 1200 (.mul 455 407) gate1200).symm
def term1201 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1199 A v) (term1200 A v)
private theorem gate1201 : checkedNodeGate 1201 (.add 1199 1200) = true := by decide +kernel
theorem term1201_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1201 realArithmetic V = V 1201 := by
  rw [term1201,term1199_correct V h,term1200_correct V h]
  exact (h 1201 (.add 1199 1200) gate1201).symm
def term1202 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1201 A v) (term126 A v)
private theorem gate1202 : checkedNodeGate 1202 (.mul 1201 126) = true := by decide +kernel
theorem term1202_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1202 realArithmetic V = V 1202 := by
  rw [term1202,term1201_correct V h,term126_correct V h]
  exact (h 1202 (.mul 1201 126) gate1202).symm
def term1203 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1202 A v) (term1118 A v)
private theorem gate1203 : checkedNodeGate 1203 (.mul 1202 1118) = true := by decide +kernel
theorem term1203_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1203 realArithmetic V = V 1203 := by
  rw [term1203,term1202_correct V h,term1118_correct V h]
  exact (h 1203 (.mul 1202 1118) gate1203).symm
def term1204 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1196 A v) (term1203 A v)
private theorem gate1204 : checkedNodeGate 1204 (.add 1196 1203) = true := by decide +kernel
theorem term1204_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1204 realArithmetic V = V 1204 := by
  rw [term1204,term1196_correct V h,term1203_correct V h]
  exact (h 1204 (.add 1196 1203) gate1204).symm
def term1205 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 4320
private theorem gate1205 : checkedNodeGate 1205 (.constant (4320:ℚ)) = true := by decide +kernel
theorem term1205_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1205 realArithmetic V = V 1205 := by
  rw [term1205]
  have hh := h 1205 (.constant (4320:ℚ)) gate1205
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1206 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term1205 A v)
private theorem gate1206 : checkedNodeGate 1206 (.mul 451 1205) = true := by decide +kernel
theorem term1206_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1206 realArithmetic V = V 1206 := by
  rw [term1206,term451_correct V h,term1205_correct V h]
  exact (h 1206 (.mul 451 1205) gate1206).symm
def term1207 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1206 A v) (term419 A v)
private theorem gate1207 : checkedNodeGate 1207 (.mul 1206 419) = true := by decide +kernel
theorem term1207_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1207 realArithmetic V = V 1207 := by
  rw [term1207,term1206_correct V h,term419_correct V h]
  exact (h 1207 (.mul 1206 419) gate1207).symm
def term1208 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term423 A v)
private theorem gate1208 : checkedNodeGate 1208 (.mul 455 423) = true := by decide +kernel
theorem term1208_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1208 realArithmetic V = V 1208 := by
  rw [term1208,term455_correct V h,term423_correct V h]
  exact (h 1208 (.mul 455 423) gate1208).symm
def term1209 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1207 A v) (term1208 A v)
private theorem gate1209 : checkedNodeGate 1209 (.add 1207 1208) = true := by decide +kernel
theorem term1209_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1209 realArithmetic V = V 1209 := by
  rw [term1209,term1207_correct V h,term1208_correct V h]
  exact (h 1209 (.add 1207 1208) gate1209).symm
def term1210 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1209 A v) (term126 A v)
private theorem gate1210 : checkedNodeGate 1210 (.mul 1209 126) = true := by decide +kernel
theorem term1210_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1210 realArithmetic V = V 1210 := by
  rw [term1210,term1209_correct V h,term126_correct V h]
  exact (h 1210 (.mul 1209 126) gate1210).symm
def term1211 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1210 A v) (term1127 A v)
private theorem gate1211 : checkedNodeGate 1211 (.mul 1210 1127) = true := by decide +kernel
theorem term1211_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1211 realArithmetic V = V 1211 := by
  rw [term1211,term1210_correct V h,term1127_correct V h]
  exact (h 1211 (.mul 1210 1127) gate1211).symm
def term1212 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1204 A v) (term1211 A v)
private theorem gate1212 : checkedNodeGate 1212 (.add 1204 1211) = true := by decide +kernel
theorem term1212_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1212 realArithmetic V = V 1212 := by
  rw [term1212,term1204_correct V h,term1211_correct V h]
  exact (h 1212 (.add 1204 1211) gate1212).symm
def term1213 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 4752
private theorem gate1213 : checkedNodeGate 1213 (.constant (4752:ℚ)) = true := by decide +kernel
theorem term1213_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1213 realArithmetic V = V 1213 := by
  rw [term1213]
  have hh := h 1213 (.constant (4752:ℚ)) gate1213
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1214 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term451 A v) (term1213 A v)
private theorem gate1214 : checkedNodeGate 1214 (.mul 451 1213) = true := by decide +kernel
theorem term1214_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1214 realArithmetic V = V 1214 := by
  rw [term1214,term451_correct V h,term1213_correct V h]
  exact (h 1214 (.mul 451 1213) gate1214).symm
def term1215 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1214 A v) (term435 A v)
private theorem gate1215 : checkedNodeGate 1215 (.mul 1214 435) = true := by decide +kernel
theorem term1215_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1215 realArithmetic V = V 1215 := by
  rw [term1215,term1214_correct V h,term435_correct V h]
  exact (h 1215 (.mul 1214 435) gate1215).symm
def term1216 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term455 A v) (term439 A v)
private theorem gate1216 : checkedNodeGate 1216 (.mul 455 439) = true := by decide +kernel
theorem term1216_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1216 realArithmetic V = V 1216 := by
  rw [term1216,term455_correct V h,term439_correct V h]
  exact (h 1216 (.mul 455 439) gate1216).symm
def term1217 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.add (term1215 A v) (term1216 A v)
private theorem gate1217 : checkedNodeGate 1217 (.add 1215 1216) = true := by decide +kernel
theorem term1217_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1217 realArithmetic V = V 1217 := by
  rw [term1217,term1215_correct V h,term1216_correct V h]
  exact (h 1217 (.add 1215 1216) gate1217).symm
def term1218 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.mul (term1217 A v) (term126 A v)
private theorem gate1218 : checkedNodeGate 1218 (.mul 1217 126) = true := by decide +kernel
theorem term1218_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1218 realArithmetic V = V 1218 := by
  rw [term1218,term1217_correct V h,term126_correct V h]
  exact (h 1218 (.mul 1217 126) gate1218).symm
def term1219 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.nat 138
private theorem gate1219 : checkedNodeGate 1219 (.constant (138:ℚ)) = true := by decide +kernel
theorem term1219_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1219 realArithmetic V = V 1219 := by
  rw [term1219]
  have hh := h 1219 (.constant (138:ℚ)) gate1219
  simpa only [Instruction.toExpression,Smale7.Expression.eval,realArithmetic,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using hh.symm
def term1220 {α : Type} (A : NodeArithmetic α) (v : ℕ → α) : α := A.inv (term1219 A v)
private theorem gate1220 : checkedNodeGate 1220 (.inv 1219) = true := by decide +kernel
theorem term1220_correct (V : ℕ → ℝ) (h : NodeEquations V) : term1220 realArithmetic V = V 1220 := by
  rw [term1220,term1219_correct V h]
  exact (h 1220 (.inv 1219) gate1220).symm
end Smale7.C07
