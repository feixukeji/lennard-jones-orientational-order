import LJ.Cert.Data

/-! Reference solutions of the one-parameter family (untrusted; `scripts/generate_tau.py`). -/

namespace LJCert

def refTS : String := include_str ".." / ".." / "data" / "refT.txt"

end LJCert
