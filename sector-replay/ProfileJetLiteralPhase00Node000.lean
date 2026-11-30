/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ProfileJetPilot

namespace Smale7.Fast.Profile.ProfileJets.LiteralPhase.S00

abbrev phase0 : PhaseLookup.Packed := Pilot.phase
theorem phase0_ok (f : Fin 9) : PhaseLookup.checks 0 phase0 f = true :=
  Pilot.phase_ok f

end Smale7.Fast.Profile.ProfileJets.LiteralPhase.S00
