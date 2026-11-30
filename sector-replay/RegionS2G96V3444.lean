/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FastArchive
namespace Smale7.Fast
open SphericalLogEnergy.Sector
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def regionS2G96V3444 : Box := ⟨(1937019536034819/4503599627370496),(3969264434486613/9007199254740992),(0/1),(4998995586381251/72057594037927936),(0/1),(4998995586381251/36028797018963968)⟩
def selectS2G96V3444 (row : ℕ) : Bool := row ≤ 3444 && ([3444] : List ℕ).contains row
theorem checkedRegionS2G96V3444 : matchesRegion selectS2G96V3444 regionS2G96V3444 Archive.branch1 = true := by decide +kernel
theorem memberS2G96V3444L3444 : Archive.branch1.HasNumeric 3444 ⟨(1937019536034819/4503599627370496),(3969264434486613/9007199254740992),0,(4998995586381251/72057594037927936),0,(4998995586381251/36028797018963968)⟩ := (Tree.HasNumeric.left (Tree.HasNumeric.right (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.right (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.right (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.left (Tree.HasNumeric.here 3444 ⟨(1937019536034819/4503599627370496),(3969264434486613/9007199254740992),0,(4998995586381251/72057594037927936),0,(4998995586381251/36028797018963968)⟩)))))))))))))
end Smale7.Fast
