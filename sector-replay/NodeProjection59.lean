/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NodeChecks59At0
import NodeChecks59At128
import NodeChecks59At256
import NodeChecks59At384
import NodeChecks59At512
import NodeChecks59At640
import NodeChecks59At768
import NodeChecks59At896
import NodeChecks59At1024
import NodeChecks59At1152
namespace Smale7.C07
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem nodeProjection59 (v : ℕ → ℝ) :
    runReal weightedNode.code 69 (fun j => runReal sectorProgram 2541 v (nodeMap59 j)) = (fun j => runReal sectorProgram 2541 v (nodeMap59 j)) := by
  apply checked_projection weightedNode wholeSector weightedLookup sectorLookup nodeMap59 _ v
  intro k
  have hk := k.isLt
  change k.val < 1189 at hk
  by_cases h0 : k.val < 16
  · have e : 69+k.val = 69+(k.val-0) := by omega
    rw [e]
    exact projection59valid0 ⟨k.val-0,by omega⟩
  by_cases h16 : k.val < 32
  · have e : 69+k.val = 85+(k.val-16) := by omega
    rw [e]
    exact projection59valid16 ⟨k.val-16,by omega⟩
  by_cases h32 : k.val < 48
  · have e : 69+k.val = 101+(k.val-32) := by omega
    rw [e]
    exact projection59valid32 ⟨k.val-32,by omega⟩
  by_cases h48 : k.val < 64
  · have e : 69+k.val = 117+(k.val-48) := by omega
    rw [e]
    exact projection59valid48 ⟨k.val-48,by omega⟩
  by_cases h64 : k.val < 80
  · have e : 69+k.val = 133+(k.val-64) := by omega
    rw [e]
    exact projection59valid64 ⟨k.val-64,by omega⟩
  by_cases h80 : k.val < 96
  · have e : 69+k.val = 149+(k.val-80) := by omega
    rw [e]
    exact projection59valid80 ⟨k.val-80,by omega⟩
  by_cases h96 : k.val < 112
  · have e : 69+k.val = 165+(k.val-96) := by omega
    rw [e]
    exact projection59valid96 ⟨k.val-96,by omega⟩
  by_cases h112 : k.val < 128
  · have e : 69+k.val = 181+(k.val-112) := by omega
    rw [e]
    exact projection59valid112 ⟨k.val-112,by omega⟩
  by_cases h128 : k.val < 144
  · have e : 69+k.val = 197+(k.val-128) := by omega
    rw [e]
    exact projection59valid128 ⟨k.val-128,by omega⟩
  by_cases h144 : k.val < 160
  · have e : 69+k.val = 213+(k.val-144) := by omega
    rw [e]
    exact projection59valid144 ⟨k.val-144,by omega⟩
  by_cases h160 : k.val < 176
  · have e : 69+k.val = 229+(k.val-160) := by omega
    rw [e]
    exact projection59valid160 ⟨k.val-160,by omega⟩
  by_cases h176 : k.val < 192
  · have e : 69+k.val = 245+(k.val-176) := by omega
    rw [e]
    exact projection59valid176 ⟨k.val-176,by omega⟩
  by_cases h192 : k.val < 208
  · have e : 69+k.val = 261+(k.val-192) := by omega
    rw [e]
    exact projection59valid192 ⟨k.val-192,by omega⟩
  by_cases h208 : k.val < 224
  · have e : 69+k.val = 277+(k.val-208) := by omega
    rw [e]
    exact projection59valid208 ⟨k.val-208,by omega⟩
  by_cases h224 : k.val < 240
  · have e : 69+k.val = 293+(k.val-224) := by omega
    rw [e]
    exact projection59valid224 ⟨k.val-224,by omega⟩
  by_cases h240 : k.val < 256
  · have e : 69+k.val = 309+(k.val-240) := by omega
    rw [e]
    exact projection59valid240 ⟨k.val-240,by omega⟩
  by_cases h256 : k.val < 272
  · have e : 69+k.val = 325+(k.val-256) := by omega
    rw [e]
    exact projection59valid256 ⟨k.val-256,by omega⟩
  by_cases h272 : k.val < 288
  · have e : 69+k.val = 341+(k.val-272) := by omega
    rw [e]
    exact projection59valid272 ⟨k.val-272,by omega⟩
  by_cases h288 : k.val < 304
  · have e : 69+k.val = 357+(k.val-288) := by omega
    rw [e]
    exact projection59valid288 ⟨k.val-288,by omega⟩
  by_cases h304 : k.val < 320
  · have e : 69+k.val = 373+(k.val-304) := by omega
    rw [e]
    exact projection59valid304 ⟨k.val-304,by omega⟩
  by_cases h320 : k.val < 336
  · have e : 69+k.val = 389+(k.val-320) := by omega
    rw [e]
    exact projection59valid320 ⟨k.val-320,by omega⟩
  by_cases h336 : k.val < 352
  · have e : 69+k.val = 405+(k.val-336) := by omega
    rw [e]
    exact projection59valid336 ⟨k.val-336,by omega⟩
  by_cases h352 : k.val < 368
  · have e : 69+k.val = 421+(k.val-352) := by omega
    rw [e]
    exact projection59valid352 ⟨k.val-352,by omega⟩
  by_cases h368 : k.val < 384
  · have e : 69+k.val = 437+(k.val-368) := by omega
    rw [e]
    exact projection59valid368 ⟨k.val-368,by omega⟩
  by_cases h384 : k.val < 400
  · have e : 69+k.val = 453+(k.val-384) := by omega
    rw [e]
    exact projection59valid384 ⟨k.val-384,by omega⟩
  by_cases h400 : k.val < 416
  · have e : 69+k.val = 469+(k.val-400) := by omega
    rw [e]
    exact projection59valid400 ⟨k.val-400,by omega⟩
  by_cases h416 : k.val < 432
  · have e : 69+k.val = 485+(k.val-416) := by omega
    rw [e]
    exact projection59valid416 ⟨k.val-416,by omega⟩
  by_cases h432 : k.val < 448
  · have e : 69+k.val = 501+(k.val-432) := by omega
    rw [e]
    exact projection59valid432 ⟨k.val-432,by omega⟩
  by_cases h448 : k.val < 464
  · have e : 69+k.val = 517+(k.val-448) := by omega
    rw [e]
    exact projection59valid448 ⟨k.val-448,by omega⟩
  by_cases h464 : k.val < 480
  · have e : 69+k.val = 533+(k.val-464) := by omega
    rw [e]
    exact projection59valid464 ⟨k.val-464,by omega⟩
  by_cases h480 : k.val < 496
  · have e : 69+k.val = 549+(k.val-480) := by omega
    rw [e]
    exact projection59valid480 ⟨k.val-480,by omega⟩
  by_cases h496 : k.val < 512
  · have e : 69+k.val = 565+(k.val-496) := by omega
    rw [e]
    exact projection59valid496 ⟨k.val-496,by omega⟩
  by_cases h512 : k.val < 528
  · have e : 69+k.val = 581+(k.val-512) := by omega
    rw [e]
    exact projection59valid512 ⟨k.val-512,by omega⟩
  by_cases h528 : k.val < 544
  · have e : 69+k.val = 597+(k.val-528) := by omega
    rw [e]
    exact projection59valid528 ⟨k.val-528,by omega⟩
  by_cases h544 : k.val < 560
  · have e : 69+k.val = 613+(k.val-544) := by omega
    rw [e]
    exact projection59valid544 ⟨k.val-544,by omega⟩
  by_cases h560 : k.val < 576
  · have e : 69+k.val = 629+(k.val-560) := by omega
    rw [e]
    exact projection59valid560 ⟨k.val-560,by omega⟩
  by_cases h576 : k.val < 592
  · have e : 69+k.val = 645+(k.val-576) := by omega
    rw [e]
    exact projection59valid576 ⟨k.val-576,by omega⟩
  by_cases h592 : k.val < 608
  · have e : 69+k.val = 661+(k.val-592) := by omega
    rw [e]
    exact projection59valid592 ⟨k.val-592,by omega⟩
  by_cases h608 : k.val < 624
  · have e : 69+k.val = 677+(k.val-608) := by omega
    rw [e]
    exact projection59valid608 ⟨k.val-608,by omega⟩
  by_cases h624 : k.val < 640
  · have e : 69+k.val = 693+(k.val-624) := by omega
    rw [e]
    exact projection59valid624 ⟨k.val-624,by omega⟩
  by_cases h640 : k.val < 656
  · have e : 69+k.val = 709+(k.val-640) := by omega
    rw [e]
    exact projection59valid640 ⟨k.val-640,by omega⟩
  by_cases h656 : k.val < 672
  · have e : 69+k.val = 725+(k.val-656) := by omega
    rw [e]
    exact projection59valid656 ⟨k.val-656,by omega⟩
  by_cases h672 : k.val < 688
  · have e : 69+k.val = 741+(k.val-672) := by omega
    rw [e]
    exact projection59valid672 ⟨k.val-672,by omega⟩
  by_cases h688 : k.val < 704
  · have e : 69+k.val = 757+(k.val-688) := by omega
    rw [e]
    exact projection59valid688 ⟨k.val-688,by omega⟩
  by_cases h704 : k.val < 720
  · have e : 69+k.val = 773+(k.val-704) := by omega
    rw [e]
    exact projection59valid704 ⟨k.val-704,by omega⟩
  by_cases h720 : k.val < 736
  · have e : 69+k.val = 789+(k.val-720) := by omega
    rw [e]
    exact projection59valid720 ⟨k.val-720,by omega⟩
  by_cases h736 : k.val < 752
  · have e : 69+k.val = 805+(k.val-736) := by omega
    rw [e]
    exact projection59valid736 ⟨k.val-736,by omega⟩
  by_cases h752 : k.val < 768
  · have e : 69+k.val = 821+(k.val-752) := by omega
    rw [e]
    exact projection59valid752 ⟨k.val-752,by omega⟩
  by_cases h768 : k.val < 784
  · have e : 69+k.val = 837+(k.val-768) := by omega
    rw [e]
    exact projection59valid768 ⟨k.val-768,by omega⟩
  by_cases h784 : k.val < 800
  · have e : 69+k.val = 853+(k.val-784) := by omega
    rw [e]
    exact projection59valid784 ⟨k.val-784,by omega⟩
  by_cases h800 : k.val < 816
  · have e : 69+k.val = 869+(k.val-800) := by omega
    rw [e]
    exact projection59valid800 ⟨k.val-800,by omega⟩
  by_cases h816 : k.val < 832
  · have e : 69+k.val = 885+(k.val-816) := by omega
    rw [e]
    exact projection59valid816 ⟨k.val-816,by omega⟩
  by_cases h832 : k.val < 848
  · have e : 69+k.val = 901+(k.val-832) := by omega
    rw [e]
    exact projection59valid832 ⟨k.val-832,by omega⟩
  by_cases h848 : k.val < 864
  · have e : 69+k.val = 917+(k.val-848) := by omega
    rw [e]
    exact projection59valid848 ⟨k.val-848,by omega⟩
  by_cases h864 : k.val < 880
  · have e : 69+k.val = 933+(k.val-864) := by omega
    rw [e]
    exact projection59valid864 ⟨k.val-864,by omega⟩
  by_cases h880 : k.val < 896
  · have e : 69+k.val = 949+(k.val-880) := by omega
    rw [e]
    exact projection59valid880 ⟨k.val-880,by omega⟩
  by_cases h896 : k.val < 912
  · have e : 69+k.val = 965+(k.val-896) := by omega
    rw [e]
    exact projection59valid896 ⟨k.val-896,by omega⟩
  by_cases h912 : k.val < 928
  · have e : 69+k.val = 981+(k.val-912) := by omega
    rw [e]
    exact projection59valid912 ⟨k.val-912,by omega⟩
  by_cases h928 : k.val < 944
  · have e : 69+k.val = 997+(k.val-928) := by omega
    rw [e]
    exact projection59valid928 ⟨k.val-928,by omega⟩
  by_cases h944 : k.val < 960
  · have e : 69+k.val = 1013+(k.val-944) := by omega
    rw [e]
    exact projection59valid944 ⟨k.val-944,by omega⟩
  by_cases h960 : k.val < 976
  · have e : 69+k.val = 1029+(k.val-960) := by omega
    rw [e]
    exact projection59valid960 ⟨k.val-960,by omega⟩
  by_cases h976 : k.val < 992
  · have e : 69+k.val = 1045+(k.val-976) := by omega
    rw [e]
    exact projection59valid976 ⟨k.val-976,by omega⟩
  by_cases h992 : k.val < 1008
  · have e : 69+k.val = 1061+(k.val-992) := by omega
    rw [e]
    exact projection59valid992 ⟨k.val-992,by omega⟩
  by_cases h1008 : k.val < 1024
  · have e : 69+k.val = 1077+(k.val-1008) := by omega
    rw [e]
    exact projection59valid1008 ⟨k.val-1008,by omega⟩
  by_cases h1024 : k.val < 1040
  · have e : 69+k.val = 1093+(k.val-1024) := by omega
    rw [e]
    exact projection59valid1024 ⟨k.val-1024,by omega⟩
  by_cases h1040 : k.val < 1056
  · have e : 69+k.val = 1109+(k.val-1040) := by omega
    rw [e]
    exact projection59valid1040 ⟨k.val-1040,by omega⟩
  by_cases h1056 : k.val < 1072
  · have e : 69+k.val = 1125+(k.val-1056) := by omega
    rw [e]
    exact projection59valid1056 ⟨k.val-1056,by omega⟩
  by_cases h1072 : k.val < 1088
  · have e : 69+k.val = 1141+(k.val-1072) := by omega
    rw [e]
    exact projection59valid1072 ⟨k.val-1072,by omega⟩
  by_cases h1088 : k.val < 1104
  · have e : 69+k.val = 1157+(k.val-1088) := by omega
    rw [e]
    exact projection59valid1088 ⟨k.val-1088,by omega⟩
  by_cases h1104 : k.val < 1120
  · have e : 69+k.val = 1173+(k.val-1104) := by omega
    rw [e]
    exact projection59valid1104 ⟨k.val-1104,by omega⟩
  by_cases h1120 : k.val < 1136
  · have e : 69+k.val = 1189+(k.val-1120) := by omega
    rw [e]
    exact projection59valid1120 ⟨k.val-1120,by omega⟩
  by_cases h1136 : k.val < 1152
  · have e : 69+k.val = 1205+(k.val-1136) := by omega
    rw [e]
    exact projection59valid1136 ⟨k.val-1136,by omega⟩
  by_cases h1152 : k.val < 1168
  · have e : 69+k.val = 1221+(k.val-1152) := by omega
    rw [e]
    exact projection59valid1152 ⟨k.val-1152,by omega⟩
  by_cases h1168 : k.val < 1184
  · have e : 69+k.val = 1237+(k.val-1168) := by omega
    rw [e]
    exact projection59valid1168 ⟨k.val-1168,by omega⟩
  have e : 69+k.val = 1253+(k.val-1184) := by omega
  rw [e]
  exact projection59valid1184 ⟨k.val-1184,by omega⟩
end Smale7.C07
