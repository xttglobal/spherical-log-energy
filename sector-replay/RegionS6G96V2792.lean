/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FastArchive
namespace Smale7.Fast
open SphericalLogEnergy.Sector
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def regionS6G96V2792 : Box := ⟨(3302686897567789/9007199254740992),(849478064996191/2251799813685248),(0/1),(4998995586381251/72057594037927936),(4998995586381251/18014398509481984),(1562186120744141/4503599627370496)⟩
def selectS6G96V2792 (row : ℕ) : Bool := row ≤ 2792 && ([2792] : List ℕ).contains row
theorem checkedRegionS6G96V2792 : matchesRegion selectS6G96V2792 regionS6G96V2792 Archive.branch1 = true := by decide +kernel
theorem memberS6G96V2792L2792 : Archive.branch1.HasNumeric 2792 ⟨(3302686897567789/9007199254740992),(849478064996191/2251799813685248),0,(4998995586381251/72057594037927936),(4998995586381251/18014398509481984),(1562186120744141/4503599627370496)⟩ := (Tree.HasNumeric.left (Tree.HasNumeric.right (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.right (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.here 2792 ⟨(3302686897567789/9007199254740992),(849478064996191/2251799813685248),0,(4998995586381251/72057594037927936),(4998995586381251/18014398509481984),(1562186120744141/4503599627370496)⟩))))))))))))))
end Smale7.Fast
