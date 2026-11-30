/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ProgramBlock
import CircuitProjection
import RegisterGroup0
import RegisterGroup4096
import RegisterGroup8192
import RegisterGroup12288
import RegisterGroup16384
import RegisterGroup20480
import RegisterGroup24576
import RegisterGroup28672
import RegisterGroup32768
import RegisterGroup36864
import RegisterGroup40960
import RegisterGroup45056
import RegisterGroup49152
import RegisterGroup53248
import RegisterGroup57344
import RegisterGroup61440
import RegisterGroup65536
import RegisterGroup69632
import RegisterGroup73728
import RegisterGroup77824
import RegisterGroup81920
import RegisterGroup86016
import RegisterGroup90112
import Smale7.Generated.SectorInputs
namespace Smale7.C07
def wholeSector : ProgramBlock 2541 94840 := ((((registerGroup0.append registerGroup4096).append (registerGroup8192.append (registerGroup12288.append registerGroup16384))).append ((registerGroup20480.append (registerGroup24576.append registerGroup28672)).append (registerGroup32768.append (registerGroup36864.append registerGroup40960)))).append (((registerGroup45056.append (registerGroup49152.append registerGroup53248)).append (registerGroup57344.append (registerGroup61440.append registerGroup65536))).append ((registerGroup69632.append (registerGroup73728.append registerGroup77824)).append (registerGroup81920.append (registerGroup86016.append registerGroup90112)))))
def sectorLookup : GateLookup wholeSector := ((((lookup0.join lookup4096).join (lookup8192.join (lookup12288.join lookup16384))).join ((lookup20480.join (lookup24576.join lookup28672)).join (lookup32768.join (lookup36864.join lookup40960)))).join (((lookup45056.join (lookup49152.join lookup53248)).join (lookup57344.join (lookup61440.join lookup65536))).join ((lookup69632.join (lookup73728.join lookup77824)).join (lookup81920.join (lookup86016.join lookup90112)))))
def sectorProgram : Program := wholeSector.code
def sectorInputCount := 2541
def sectorOutput := 94839
end Smale7.C07
