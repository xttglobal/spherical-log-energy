/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Hulla8a9abe8f08f495e4ccbJointTable
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine SectorJet
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace SectorJet.Hulla8a9abe8f08f495e4ccbJoint
namespace D000
abbrev W := Fields3.view000 G
def dirs : Array ℕ := #[0,0,0]
noncomputable def test (i : ℕ) := register W 3 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs000

def endpointResult : Array IntervalDyadic := #[fixedBox (-413327763949815144740157207) (412194468464055471974781621),fixedBox (-7201866251024036488263040042) (7235244337485656680591215003),fixedBox (-7201866251024036488263040042) (7235244337485656680591215003),fixedBox (1367273618154793173574822794985) (1609109981991145266374187481866),fixedBox (-7201866251024036488263040042) (7235244337485656680591215003),fixedBox (1367273618154793173574822794985) (1609109981991145266374187481866),fixedBox (1367273618154793173574822794985) (1609109981991145266374187481866),fixedBox (-50577270197489736857876766244894) (-45939967745585478343175830005859)]
private theorem output0 : same (W 758712) (fixedBox (-413327763949815144740157207) (412194468464055471974781621)) = true := by decide +kernel
private theorem output1 : same (W 758713) (fixedBox (-7201866251024036488263040042) (7235244337485656680591215003)) = true := by decide +kernel
private theorem output2 : same (W 758714) (fixedBox (-7201866251024036488263040042) (7235244337485656680591215003)) = true := by decide +kernel
private theorem output3 : same (W 758715) (fixedBox (1367273618154793173574822794985) (1609109981991145266374187481866)) = true := by decide +kernel
private theorem output4 : same (W 758716) (fixedBox (-7201866251024036488263040042) (7235244337485656680591215003)) = true := by decide +kernel
private theorem output5 : same (W 758717) (fixedBox (1367273618154793173574822794985) (1609109981991145266374187481866)) = true := by decide +kernel
private theorem output6 : same (W 758718) (fixedBox (1367273618154793173574822794985) (1609109981991145266374187481866)) = true := by decide +kernel
private theorem output7 : same (W 758719) (fixedBox (-50577270197489736857876766244894) (-45939967745585478343175830005859)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 3 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 8 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3
    · exact same_iff.mp output4
    · exact same_iff.mp output5
    · exact same_iff.mp output6
    · exact same_iff.mp output7

end D000
namespace D001
abbrev W := Fields3.view001 G
def dirs : Array ℕ := #[0,0,1]
noncomputable def test (i : ℕ) := register W 3 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs001

def endpointResult : Array IntervalDyadic := #[fixedBox (-413327763949815144740157207) (412194468464055471974781621),fixedBox (-2127493018414187578313447147) (2134845411693802131076868000),fixedBox (-7201866251024036488263040042) (7235244337485656680591215003),fixedBox (-46207482880957878848944084238) (45355103590706276506028546402),fixedBox (-7201866251024036488263040042) (7235244337485656680591215003),fixedBox (-46207482880957878848944084238) (45355103590706276506028546402),fixedBox (1367273618154793173574822794985) (1609109981991145266374187481866),fixedBox (-960030133691220954079073497629) (917646134071426910617115973520)]
private theorem output0 : same (W 758712) (fixedBox (-413327763949815144740157207) (412194468464055471974781621)) = true := by decide +kernel
private theorem output1 : same (W 758713) (fixedBox (-2127493018414187578313447147) (2134845411693802131076868000)) = true := by decide +kernel
private theorem output2 : same (W 758714) (fixedBox (-7201866251024036488263040042) (7235244337485656680591215003)) = true := by decide +kernel
private theorem output3 : same (W 758715) (fixedBox (-46207482880957878848944084238) (45355103590706276506028546402)) = true := by decide +kernel
private theorem output4 : same (W 758716) (fixedBox (-7201866251024036488263040042) (7235244337485656680591215003)) = true := by decide +kernel
private theorem output5 : same (W 758717) (fixedBox (-46207482880957878848944084238) (45355103590706276506028546402)) = true := by decide +kernel
private theorem output6 : same (W 758718) (fixedBox (1367273618154793173574822794985) (1609109981991145266374187481866)) = true := by decide +kernel
private theorem output7 : same (W 758719) (fixedBox (-960030133691220954079073497629) (917646134071426910617115973520)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 3 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 8 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3
    · exact same_iff.mp output4
    · exact same_iff.mp output5
    · exact same_iff.mp output6
    · exact same_iff.mp output7

end D001
namespace D002
abbrev W := Fields3.view002 G
def dirs : Array ℕ := #[0,0,2]
noncomputable def test (i : ℕ) := register W 3 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs002

def endpointResult : Array IntervalDyadic := #[fixedBox (-413327763949815144740157207) (412194468464055471974781621),fixedBox (-2506607463673189412983991994) (2508539307474022162708224819),fixedBox (-7201866251024036488263040042) (7235244337485656680591215003),fixedBox (18395406906170621267772443850) (120706685661132056390736295289),fixedBox (-7201866251024036488263040042) (7235244337485656680591215003),fixedBox (18395406906170621267772443850) (120706685661132056390736295289),fixedBox (1367273618154793173574822794985) (1609109981991145266374187481866),fixedBox (-6223917336127072494542993139139) (-4186136619546574898084256338979)]
private theorem output0 : same (W 758712) (fixedBox (-413327763949815144740157207) (412194468464055471974781621)) = true := by decide +kernel
private theorem output1 : same (W 758713) (fixedBox (-2506607463673189412983991994) (2508539307474022162708224819)) = true := by decide +kernel
private theorem output2 : same (W 758714) (fixedBox (-7201866251024036488263040042) (7235244337485656680591215003)) = true := by decide +kernel
private theorem output3 : same (W 758715) (fixedBox (18395406906170621267772443850) (120706685661132056390736295289)) = true := by decide +kernel
private theorem output4 : same (W 758716) (fixedBox (-7201866251024036488263040042) (7235244337485656680591215003)) = true := by decide +kernel
private theorem output5 : same (W 758717) (fixedBox (18395406906170621267772443850) (120706685661132056390736295289)) = true := by decide +kernel
private theorem output6 : same (W 758718) (fixedBox (1367273618154793173574822794985) (1609109981991145266374187481866)) = true := by decide +kernel
private theorem output7 : same (W 758719) (fixedBox (-6223917336127072494542993139139) (-4186136619546574898084256338979)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 3 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 8 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3
    · exact same_iff.mp output4
    · exact same_iff.mp output5
    · exact same_iff.mp output6
    · exact same_iff.mp output7

end D002
namespace D011
abbrev W := Fields3.view011 G
def dirs : Array ℕ := #[0,1,1]
noncomputable def test (i : ℕ) := register W 3 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs011

def endpointResult : Array IntervalDyadic := #[fixedBox (-413327763949815144740157207) (412194468464055471974781621),fixedBox (-2127493018414187578313447147) (2134845411693802131076868000),fixedBox (-2127493018414187578313447147) (2134845411693802131076868000),fixedBox (-3860625325371085076026420305) (34212947214869431332548151705),fixedBox (-7201866251024036488263040042) (7235244337485656680591215003),fixedBox (-46207482880957878848944084238) (45355103590706276506028546402),fixedBox (-46207482880957878848944084238) (45355103590706276506028546402),fixedBox (-2011647107104455602531294746557) (-1104800982406589852509263674024)]
private theorem output0 : same (W 758712) (fixedBox (-413327763949815144740157207) (412194468464055471974781621)) = true := by decide +kernel
private theorem output1 : same (W 758713) (fixedBox (-2127493018414187578313447147) (2134845411693802131076868000)) = true := by decide +kernel
private theorem output2 : same (W 758714) (fixedBox (-2127493018414187578313447147) (2134845411693802131076868000)) = true := by decide +kernel
private theorem output3 : same (W 758715) (fixedBox (-3860625325371085076026420305) (34212947214869431332548151705)) = true := by decide +kernel
private theorem output4 : same (W 758716) (fixedBox (-7201866251024036488263040042) (7235244337485656680591215003)) = true := by decide +kernel
private theorem output5 : same (W 758717) (fixedBox (-46207482880957878848944084238) (45355103590706276506028546402)) = true := by decide +kernel
private theorem output6 : same (W 758718) (fixedBox (-46207482880957878848944084238) (45355103590706276506028546402)) = true := by decide +kernel
private theorem output7 : same (W 758719) (fixedBox (-2011647107104455602531294746557) (-1104800982406589852509263674024)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 3 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 8 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3
    · exact same_iff.mp output4
    · exact same_iff.mp output5
    · exact same_iff.mp output6
    · exact same_iff.mp output7

end D011
namespace D012
abbrev W := Fields3.view012 G
def dirs : Array ℕ := #[0,1,2]
noncomputable def test (i : ℕ) := register W 3 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs012

def endpointResult : Array IntervalDyadic := #[fixedBox (-413327763949815144740157207) (412194468464055471974781621),fixedBox (-2506607463673189412983991994) (2508539307474022162708224819),fixedBox (-2127493018414187578313447147) (2134845411693802131076868000),fixedBox (-19682288172463282863930866120) (19414406364733701605603528258),fixedBox (-7201866251024036488263040042) (7235244337485656680591215003),fixedBox (18395406906170621267772443850) (120706685661132056390736295289),fixedBox (-46207482880957878848944084238) (45355103590706276506028546402),fixedBox (-470649652613411232499840189928) (452394890534240818563276851566)]
private theorem output0 : same (W 758712) (fixedBox (-413327763949815144740157207) (412194468464055471974781621)) = true := by decide +kernel
private theorem output1 : same (W 758713) (fixedBox (-2506607463673189412983991994) (2508539307474022162708224819)) = true := by decide +kernel
private theorem output2 : same (W 758714) (fixedBox (-2127493018414187578313447147) (2134845411693802131076868000)) = true := by decide +kernel
private theorem output3 : same (W 758715) (fixedBox (-19682288172463282863930866120) (19414406364733701605603528258)) = true := by decide +kernel
private theorem output4 : same (W 758716) (fixedBox (-7201866251024036488263040042) (7235244337485656680591215003)) = true := by decide +kernel
private theorem output5 : same (W 758717) (fixedBox (18395406906170621267772443850) (120706685661132056390736295289)) = true := by decide +kernel
private theorem output6 : same (W 758718) (fixedBox (-46207482880957878848944084238) (45355103590706276506028546402)) = true := by decide +kernel
private theorem output7 : same (W 758719) (fixedBox (-470649652613411232499840189928) (452394890534240818563276851566)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 3 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 8 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3
    · exact same_iff.mp output4
    · exact same_iff.mp output5
    · exact same_iff.mp output6
    · exact same_iff.mp output7

end D012
namespace D022
abbrev W := Fields3.view022 G
def dirs : Array ℕ := #[0,2,2]
noncomputable def test (i : ℕ) := register W 3 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs022

def endpointResult : Array IntervalDyadic := #[fixedBox (-413327763949815144740157207) (412194468464055471974781621),fixedBox (-2506607463673189412983991994) (2508539307474022162708224819),fixedBox (-2506607463673189412983991994) (2508539307474022162708224819),fixedBox (-3728569534843326024110025629) (36421265187301631424851913651),fixedBox (-7201866251024036488263040042) (7235244337485656680591215003),fixedBox (18395406906170621267772443850) (120706685661132056390736295289),fixedBox (18395406906170621267772443850) (120706685661132056390736295289),fixedBox (-2093883011484803612779779909195) (-1153492345667697018107689585136)]
private theorem output0 : same (W 758712) (fixedBox (-413327763949815144740157207) (412194468464055471974781621)) = true := by decide +kernel
private theorem output1 : same (W 758713) (fixedBox (-2506607463673189412983991994) (2508539307474022162708224819)) = true := by decide +kernel
private theorem output2 : same (W 758714) (fixedBox (-2506607463673189412983991994) (2508539307474022162708224819)) = true := by decide +kernel
private theorem output3 : same (W 758715) (fixedBox (-3728569534843326024110025629) (36421265187301631424851913651)) = true := by decide +kernel
private theorem output4 : same (W 758716) (fixedBox (-7201866251024036488263040042) (7235244337485656680591215003)) = true := by decide +kernel
private theorem output5 : same (W 758717) (fixedBox (18395406906170621267772443850) (120706685661132056390736295289)) = true := by decide +kernel
private theorem output6 : same (W 758718) (fixedBox (18395406906170621267772443850) (120706685661132056390736295289)) = true := by decide +kernel
private theorem output7 : same (W 758719) (fixedBox (-2093883011484803612779779909195) (-1153492345667697018107689585136)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 3 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 8 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3
    · exact same_iff.mp output4
    · exact same_iff.mp output5
    · exact same_iff.mp output6
    · exact same_iff.mp output7

end D022
namespace D111
abbrev W := Fields3.view111 G
def dirs : Array ℕ := #[1,1,1]
noncomputable def test (i : ℕ) := register W 3 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs111

def endpointResult : Array IntervalDyadic := #[fixedBox (-413327763949815144740157207) (412194468464055471974781621),fixedBox (-2127493018414187578313447147) (2134845411693802131076868000),fixedBox (-2127493018414187578313447147) (2134845411693802131076868000),fixedBox (-3860625325371085076026420305) (34212947214869431332548151705),fixedBox (-2127493018414187578313447147) (2134845411693802131076868000),fixedBox (-3860625325371085076026420305) (34212947214869431332548151705),fixedBox (-3860625325371085076026420305) (34212947214869431332548151705),fixedBox (-226873608158083755436270491566) (219246309363652933359845707463)]
private theorem output0 : same (W 758712) (fixedBox (-413327763949815144740157207) (412194468464055471974781621)) = true := by decide +kernel
private theorem output1 : same (W 758713) (fixedBox (-2127493018414187578313447147) (2134845411693802131076868000)) = true := by decide +kernel
private theorem output2 : same (W 758714) (fixedBox (-2127493018414187578313447147) (2134845411693802131076868000)) = true := by decide +kernel
private theorem output3 : same (W 758715) (fixedBox (-3860625325371085076026420305) (34212947214869431332548151705)) = true := by decide +kernel
private theorem output4 : same (W 758716) (fixedBox (-2127493018414187578313447147) (2134845411693802131076868000)) = true := by decide +kernel
private theorem output5 : same (W 758717) (fixedBox (-3860625325371085076026420305) (34212947214869431332548151705)) = true := by decide +kernel
private theorem output6 : same (W 758718) (fixedBox (-3860625325371085076026420305) (34212947214869431332548151705)) = true := by decide +kernel
private theorem output7 : same (W 758719) (fixedBox (-226873608158083755436270491566) (219246309363652933359845707463)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 3 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 8 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3
    · exact same_iff.mp output4
    · exact same_iff.mp output5
    · exact same_iff.mp output6
    · exact same_iff.mp output7

end D111
namespace D112
abbrev W := Fields3.view112 G
def dirs : Array ℕ := #[1,1,2]
noncomputable def test (i : ℕ) := register W 3 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs112

def endpointResult : Array IntervalDyadic := #[fixedBox (-413327763949815144740157207) (412194468464055471974781621),fixedBox (-2506607463673189412983991994) (2508539307474022162708224819),fixedBox (-2127493018414187578313447147) (2134845411693802131076868000),fixedBox (-19682288172463282863930866120) (19414406364733701605603528258),fixedBox (-2127493018414187578313447147) (2134845411693802131076868000),fixedBox (-19682288172463282863930866120) (19414406364733701605603528258),fixedBox (-3860625325371085076026420305) (34212947214869431332548151705),fixedBox (-705633579464063976666079243525) (-258098940051067254645512938805)]
private theorem output0 : same (W 758712) (fixedBox (-413327763949815144740157207) (412194468464055471974781621)) = true := by decide +kernel
private theorem output1 : same (W 758713) (fixedBox (-2506607463673189412983991994) (2508539307474022162708224819)) = true := by decide +kernel
private theorem output2 : same (W 758714) (fixedBox (-2127493018414187578313447147) (2134845411693802131076868000)) = true := by decide +kernel
private theorem output3 : same (W 758715) (fixedBox (-19682288172463282863930866120) (19414406364733701605603528258)) = true := by decide +kernel
private theorem output4 : same (W 758716) (fixedBox (-2127493018414187578313447147) (2134845411693802131076868000)) = true := by decide +kernel
private theorem output5 : same (W 758717) (fixedBox (-19682288172463282863930866120) (19414406364733701605603528258)) = true := by decide +kernel
private theorem output6 : same (W 758718) (fixedBox (-3860625325371085076026420305) (34212947214869431332548151705)) = true := by decide +kernel
private theorem output7 : same (W 758719) (fixedBox (-705633579464063976666079243525) (-258098940051067254645512938805)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 3 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 8 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3
    · exact same_iff.mp output4
    · exact same_iff.mp output5
    · exact same_iff.mp output6
    · exact same_iff.mp output7

end D112
namespace D122
abbrev W := Fields3.view122 G
def dirs : Array ℕ := #[1,2,2]
noncomputable def test (i : ℕ) := register W 3 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs122

def endpointResult : Array IntervalDyadic := #[fixedBox (-413327763949815144740157207) (412194468464055471974781621),fixedBox (-2506607463673189412983991994) (2508539307474022162708224819),fixedBox (-2506607463673189412983991994) (2508539307474022162708224819),fixedBox (-3728569534843326024110025629) (36421265187301631424851913651),fixedBox (-2127493018414187578313447147) (2134845411693802131076868000),fixedBox (-19682288172463282863930866120) (19414406364733701605603528258),fixedBox (-19682288172463282863930866120) (19414406364733701605603528258),fixedBox (-226552316073012735635781770282) (218773413764157637442505899379)]
private theorem output0 : same (W 758712) (fixedBox (-413327763949815144740157207) (412194468464055471974781621)) = true := by decide +kernel
private theorem output1 : same (W 758713) (fixedBox (-2506607463673189412983991994) (2508539307474022162708224819)) = true := by decide +kernel
private theorem output2 : same (W 758714) (fixedBox (-2506607463673189412983991994) (2508539307474022162708224819)) = true := by decide +kernel
private theorem output3 : same (W 758715) (fixedBox (-3728569534843326024110025629) (36421265187301631424851913651)) = true := by decide +kernel
private theorem output4 : same (W 758716) (fixedBox (-2127493018414187578313447147) (2134845411693802131076868000)) = true := by decide +kernel
private theorem output5 : same (W 758717) (fixedBox (-19682288172463282863930866120) (19414406364733701605603528258)) = true := by decide +kernel
private theorem output6 : same (W 758718) (fixedBox (-19682288172463282863930866120) (19414406364733701605603528258)) = true := by decide +kernel
private theorem output7 : same (W 758719) (fixedBox (-226552316073012735635781770282) (218773413764157637442505899379)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 3 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 8 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3
    · exact same_iff.mp output4
    · exact same_iff.mp output5
    · exact same_iff.mp output6
    · exact same_iff.mp output7

end D122
namespace D222
abbrev W := Fields3.view222 G
def dirs : Array ℕ := #[2,2,2]
noncomputable def test (i : ℕ) := register W 3 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs222

def endpointResult : Array IntervalDyadic := #[fixedBox (-413327763949815144740157207) (412194468464055471974781621),fixedBox (-2506607463673189412983991994) (2508539307474022162708224819),fixedBox (-2506607463673189412983991994) (2508539307474022162708224819),fixedBox (-3728569534843326024110025629) (36421265187301631424851913651),fixedBox (-2506607463673189412983991994) (2508539307474022162708224819),fixedBox (-3728569534843326024110025629) (36421265187301631424851913651),fixedBox (-3728569534843326024110025629) (36421265187301631424851913651),fixedBox (-731083065895721088812588027029) (-283592699135901240514628794551)]
private theorem output0 : same (W 758712) (fixedBox (-413327763949815144740157207) (412194468464055471974781621)) = true := by decide +kernel
private theorem output1 : same (W 758713) (fixedBox (-2506607463673189412983991994) (2508539307474022162708224819)) = true := by decide +kernel
private theorem output2 : same (W 758714) (fixedBox (-2506607463673189412983991994) (2508539307474022162708224819)) = true := by decide +kernel
private theorem output3 : same (W 758715) (fixedBox (-3728569534843326024110025629) (36421265187301631424851913651)) = true := by decide +kernel
private theorem output4 : same (W 758716) (fixedBox (-2506607463673189412983991994) (2508539307474022162708224819)) = true := by decide +kernel
private theorem output5 : same (W 758717) (fixedBox (-3728569534843326024110025629) (36421265187301631424851913651)) = true := by decide +kernel
private theorem output6 : same (W 758718) (fixedBox (-3728569534843326024110025629) (36421265187301631424851913651)) = true := by decide +kernel
private theorem output7 : same (W 758719) (fixedBox (-731083065895721088812588027029) (-283592699135901240514628794551)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 3 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 8 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3
    · exact same_iff.mp output4
    · exact same_iff.mp output5
    · exact same_iff.mp output6
    · exact same_iff.mp output7

end D222
end SectorJet.Hulla8a9abe8f08f495e4ccbJoint
