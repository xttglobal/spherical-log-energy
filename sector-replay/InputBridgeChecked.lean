/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InputBridgePart0
import InputBridgePart1
import InputBridgePart2
import InputBridgePart3
import InputBridgePart4
import InputBridgePart5
import InputBridgePart6
import InputBridgePart7
import InputBridgePart8
import InputBridgePart9
import VerifiedInputBlock10
import VerifiedInputBlock11
import VerifiedInputBlock12
import VerifiedInputBlock13
import VerifiedInputBlock14
import VerifiedInputBlock15
import VerifiedInputBlock16
import VerifiedInputBlock17
import VerifiedInputBlock18
import VerifiedInputBlock19
import VerifiedInputBlock20
import VerifiedInputBlock21
import VerifiedInputBlock22
import VerifiedInputBlock23
import VerifiedInputBlock24
import VerifiedInputBlock25
noncomputable section
namespace SphericalLogEnergy.Sector
open Smale7 Smale7.C07
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

theorem archivedInputMembership (h : CalibrationEnclosures) :
    LeanCert.Engine.envMemDyadic (archivedValue h) (arrayEnv constantInputs) := by
  have tail26 := emptySuffix h
  have tail25 := prependInputBlock h (start:=2500) (size:=38) inputPart25 _ (by decide) part25_layout tail26
  have tail24 := prependInputBlock h (start:=2400) (size:=100) inputPart24 _ (by decide) part24_layout tail25
  have tail23 := prependInputBlock h (start:=2300) (size:=100) inputPart23 _ (by decide) part23_layout tail24
  have tail22 := prependInputBlock h (start:=2200) (size:=100) inputPart22 _ (by decide) part22_layout tail23
  have tail21 := prependInputBlock h (start:=2100) (size:=100) inputPart21 _ (by decide) part21_layout tail22
  have tail20 := prependInputBlock h (start:=2000) (size:=100) inputPart20 _ (by decide) part20_layout tail21
  have tail19 := prependInputBlock h (start:=1900) (size:=100) inputPart19 _ (by decide) part19_layout tail20
  have tail18 := prependInputBlock h (start:=1800) (size:=100) inputPart18 _ (by decide) part18_layout tail19
  have tail17 := prependInputBlock h (start:=1700) (size:=100) inputPart17 _ (by decide) part17_layout tail18
  have tail16 := prependInputBlock h (start:=1600) (size:=100) inputPart16 _ (by decide) part16_layout tail17
  have tail15 := prependInputBlock h (start:=1500) (size:=100) inputPart15 _ (by decide) part15_layout tail16
  have tail14 := prependInputBlock h (start:=1400) (size:=100) inputPart14 _ (by decide) part14_layout tail15
  have tail13 := prependInputBlock h (start:=1300) (size:=100) inputPart13 _ (by decide) part13_layout tail14
  have tail12 := prependInputBlock h (start:=1200) (size:=100) inputPart12 _ (by decide) part12_layout tail13
  have tail11 := prependInputBlock h (start:=1100) (size:=100) inputPart11 _ (by decide) part11_layout tail12
  have tail10 := prependInputBlock h (start:=1000) (size:=100) inputPart10 _ (by decide) part10_layout tail11
  have tail9 := prependInputBlock h (start:=900) (size:=100) inputPart9 _ (by decide) part9_layout tail10
  have tail8 := prependInputBlock h (start:=800) (size:=100) inputPart8 _ (by decide) part8_layout tail9
  have tail7 := prependInputBlock h (start:=700) (size:=100) inputPart7 _ (by decide) part7_layout tail8
  have tail6 := prependInputBlock h (start:=600) (size:=100) inputPart6 _ (by decide) part6_layout tail7
  have tail5 := prependInputBlock h (start:=500) (size:=100) inputPart5 _ (by decide) part5_layout tail6
  have tail4 := prependInputBlock h (start:=400) (size:=100) inputPart4 _ (by decide) part4_layout tail5
  have tail3 := prependInputBlock h (start:=300) (size:=100) inputPart3 _ (by decide) part3_layout tail4
  have tail2 := prependInputBlock h (start:=200) (size:=100) inputPart2 _ (by decide) part2_layout tail3
  have tail1 := prependInputBlock h (start:=100) (size:=100) inputPart1 _ (by decide) part1_layout tail2
  have tail0 := prependInputBlock h (start:=0) (size:=100) inputPart0 _ (by decide) part0_layout tail1
  intro i
  simpa only [constantInputs,Array.append_assoc,Array.append_empty,Nat.zero_add] using tail0 i
end SphericalLogEnergy.Sector