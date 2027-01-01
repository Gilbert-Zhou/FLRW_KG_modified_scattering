import FLRW.Main

example : FLRW.EdSStatement := FLRW.edsScattering
example : FLRW.ScatteringStatement := FLRW.scattering
example : FLRW.LongObstructionStatement := FLRW.longObstruction
example : FLRW.TerminalStatement := FLRW.terminalHomeomorph
example : FLRW.GrowthStatement := FLRW.growthLimits
example : FLRW.MainStatement := FLRW.main

#print FLRW.EdSStatement
#print FLRW.ScatteringStatement
#print FLRW.LongObstructionStatement
#print FLRW.TerminalStatement
#print FLRW.GrowthStatement
#print FLRW.MainStatement

#print axioms FLRW.edsScattering
#print axioms FLRW.scattering
#print axioms FLRW.longObstruction
#print axioms FLRW.terminalHomeomorph
#print axioms FLRW.growthLimits
#print axioms FLRW.main
