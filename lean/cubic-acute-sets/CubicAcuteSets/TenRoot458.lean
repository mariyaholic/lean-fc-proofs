module

public import CubicAcuteSets.ExactCerts

@[expose] public section

namespace CubicAcuteSets

def n10root458Cert : Cert := .P 66 (.C [270865562179754163357909120, 7737200803401847435989876742, 1878670723685637401545277440, 453347182363736287478785, 4159488, 5312662293228350866296, 8322652111380676608, 16320498564797906175393792, 3984496719921263149056])

theorem n10root458_checked : checkRootFast 10 14 5 2 3 0 1 2 2 (allMaskTree 10 0) n10root458Cert = true := by decide

#print axioms n10root458_checked

end CubicAcuteSets

end
