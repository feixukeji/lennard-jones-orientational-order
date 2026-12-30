/-! Data for the checkers (untrusted; produced by `scripts/generate_data.py`). -/

namespace LJCert

def quadS : String := include_str ".." / ".." / "data" / "quad.txt"
def refS : String := include_str ".." / ".." / "data" / "ref.txt"
def invS : String := include_str ".." / ".." / "data" / "inv.txt"

end LJCert
