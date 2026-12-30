import LJLocal.Const
namespace LJ.Local

open LJ

lemma z12_sharp : 6.0098139279661 ≤ zetaA2 12 ∧ zetaA2 12 ≤ 6.0098139279661082 := by
  have h := LJCheck.mem_zetaR (k := 6) (N := 60) (by norm_num) (by norm_num)
  rw [← zetaA2_twelve] at h
  have h1 := le_of_mem h 60098139279661 10000000000000 (by decide +kernel)
  have h2 := ge_of_mem h 60098139279661082 10000000000000000 (by decide +kernel)
  push_cast at h1 h2
  constructor <;> linarith


end LJ.Local
