/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LocalMidpointJointTable
open Smale7 Smale7.C07 LeanCert.Core LeanCert.Engine SectorJet
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace SectorJet.LocalMidpointJoint
namespace D00
abbrev W := Fields2.view00 G
def dirs : Array ℕ := #[0,0]
noncomputable def test (i : ℕ) := register W 2 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs00

def endpointResult : Array IntervalDyadic := #[fixedBox (308198943211137863906) (308202116440759861347),fixedBox (18965192958485964489200480) (18965192996652476672257300),fixedBox (18965192958485964489200480) (18965192996652476672257300),fixedBox (1488018604566940059813500417716) (1488018604567262579619910030514)]
private theorem output0 : same (W 379356) (fixedBox (308198943211137863906) (308202116440759861347)) = true := by decide +kernel
private theorem output1 : same (W 379357) (fixedBox (18965192958485964489200480) (18965192996652476672257300)) = true := by decide +kernel
private theorem output2 : same (W 379358) (fixedBox (18965192958485964489200480) (18965192996652476672257300)) = true := by decide +kernel
private theorem output3 : same (W 379359) (fixedBox (1488018604566940059813500417716) (1488018604567262579619910030514)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 2 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 4 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3

end D00
namespace D11
abbrev W := Fields2.view11 G
def dirs : Array ℕ := #[1,1]
noncomputable def test (i : ℕ) := register W 2 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs11

def endpointResult : Array IntervalDyadic := #[fixedBox (308198943211137863906) (308202116440759861347),fixedBox (2286759632718478676116129) (2286759638923660947887086),fixedBox (2286759632718478676116129) (2286759638923660947887086),fixedBox (15244959710618463259233465485) (15244959710664831697247988970)]
private theorem output0 : same (W 379356) (fixedBox (308198943211137863906) (308202116440759861347)) = true := by decide +kernel
private theorem output1 : same (W 379357) (fixedBox (2286759632718478676116129) (2286759638923660947887086)) = true := by decide +kernel
private theorem output2 : same (W 379358) (fixedBox (2286759632718478676116129) (2286759638923660947887086)) = true := by decide +kernel
private theorem output3 : same (W 379359) (fixedBox (15244959710618463259233465485) (15244959710664831697247988970)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 2 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 4 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3

end D11
namespace D22
abbrev W := Fields2.view22 G
def dirs : Array ℕ := #[2,2]
noncomputable def test (i : ℕ) := register W 2 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs22

def endpointResult : Array IntervalDyadic := #[fixedBox (308198943211137863906) (308202116440759861347),fixedBox (241007732712208778265123) (241007744691191539234722),fixedBox (241007732712208778265123) (241007744691191539234722),fixedBox (16382202785908252309308960425) (16382202785962198059072173400)]
private theorem output0 : same (W 379356) (fixedBox (308198943211137863906) (308202116440759861347)) = true := by decide +kernel
private theorem output1 : same (W 379357) (fixedBox (241007732712208778265123) (241007744691191539234722)) = true := by decide +kernel
private theorem output2 : same (W 379358) (fixedBox (241007732712208778265123) (241007744691191539234722)) = true := by decide +kernel
private theorem output3 : same (W 379359) (fixedBox (16382202785908252309308960425) (16382202785962198059072173400)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 2 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 4 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3

end D22
namespace D01
abbrev W := Fields2.view01 G
def dirs : Array ℕ := #[0,1]
noncomputable def test (i : ℕ) := register W 2 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs01

def endpointResult : Array IntervalDyadic := #[fixedBox (308198943211137863906) (308202116440759861347),fixedBox (2286759632718478676116129) (2286759638923660947887086),fixedBox (18965192958485964489200480) (18965192996652476672257300),fixedBox (-233607156181649296081119746) (-233607156088907259333470735)]
private theorem output0 : same (W 379356) (fixedBox (308198943211137863906) (308202116440759861347)) = true := by decide +kernel
private theorem output1 : same (W 379357) (fixedBox (2286759632718478676116129) (2286759638923660947887086)) = true := by decide +kernel
private theorem output2 : same (W 379358) (fixedBox (18965192958485964489200480) (18965192996652476672257300)) = true := by decide +kernel
private theorem output3 : same (W 379359) (fixedBox (-233607156181649296081119746) (-233607156088907259333470735)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 2 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 4 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3

end D01
namespace D02
abbrev W := Fields2.view02 G
def dirs : Array ℕ := #[0,2]
noncomputable def test (i : ℕ) := register W 2 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs02

def endpointResult : Array IntervalDyadic := #[fixedBox (308198943211137863906) (308202116440759861347),fixedBox (241007732712208778265123) (241007744691191539234722),fixedBox (18965192958485964489200480) (18965192996652476672257300),fixedBox (69539939854245523824250502664) (69539939854404584498097787451)]
private theorem output0 : same (W 379356) (fixedBox (308198943211137863906) (308202116440759861347)) = true := by decide +kernel
private theorem output1 : same (W 379357) (fixedBox (241007732712208778265123) (241007744691191539234722)) = true := by decide +kernel
private theorem output2 : same (W 379358) (fixedBox (18965192958485964489200480) (18965192996652476672257300)) = true := by decide +kernel
private theorem output3 : same (W 379359) (fixedBox (69539939854245523824250502664) (69539939854404584498097787451)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 2 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 4 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3

end D02
namespace D12
abbrev W := Fields2.view12 G
def dirs : Array ℕ := #[1,2]
noncomputable def test (i : ℕ) := register W 2 i (sectorLookup.read i)
theorem inputs : agrees W (derivativeInput (leafInput leaf centre) dirs) := inputs12

def endpointResult : Array IntervalDyadic := #[fixedBox (308198943211137863906) (308202116440759861347),fixedBox (241007732712208778265123) (241007744691191539234722),fixedBox (2286759632718478676116129) (2286759638923660947887086),fixedBox (-72113445215959608766509391) (-72113445170531630373657822)]
private theorem output0 : same (W 379356) (fixedBox (308198943211137863906) (308202116440759861347)) = true := by decide +kernel
private theorem output1 : same (W 379357) (fixedBox (241007732712208778265123) (241007744691191539234722)) = true := by decide +kernel
private theorem output2 : same (W 379358) (fixedBox (2286759632718478676116129) (2286759638923660947887086)) = true := by decide +kernel
private theorem output3 : same (W 379359) (fixedBox (-72113445215959608766509391) (-72113445170531630373657822)) = true := by decide +kernel
theorem jet_of_registers (checkedRegisters : rangeOK test 2541 94840) : sampleJet canonicalPrograms (leafInput leaf centre) dirs = .ok endpointResult := by
  have hb := of_lookup W 2 wholeSector sectorLookup checkedRegisters
  have he := sample_of_block leaf centre dirs (by decide) W inputs hb
  apply he.trans
  apply congrArg Except.ok
  apply Array.ext
  · simp only [resultJet,Array.size_ofFn]
    rfl
  · intro i hi hj
    rw [resultJet,Array.size_ofFn] at hi
    change i < 4 at hi
    simp only [resultJet,Array.getElem_ofFn]
    interval_cases i
    · exact same_iff.mp output0
    · exact same_iff.mp output1
    · exact same_iff.mp output2
    · exact same_iff.mp output3

end D12
end SectorJet.LocalMidpointJoint
