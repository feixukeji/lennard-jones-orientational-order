import Orient.Vib.Mod.Chart

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Block
open Concrete FinVol

def rootLevel (M : ℕ) := Nat.log 16 M - 1
def patchSize (M : ℕ) := 16^rootLevel M
def blockSize (M j : ℕ) := 16^(rootLevel M-j)

theorem scale_bounds {M : ℕ} (hm : 16 ≤ M) :
    16*patchSize M ≤ M ∧ M ≤ 256*patchSize M ∧
    ∀ j ≤ rootLevel M, ((2:ℝ)^j)^4 ≤ M ∧
      ((blockSize M j:ℝ) * (2^j)^4 = patchSize M) := by
  have level : rootLevel M + 1 = Nat.log 16 M :=
    Nat.sub_add_cancel (Nat.log_pos (by decide) hm)
  have size : 16*patchSize M = 16^Nat.log 16 M := by
    rw [patchSize,← pow_succ',level]
  have lo := Nat.pow_log_le_self 16 (by omega : M ≠ 0)
  refine ⟨size.trans_le lo,?_,?_⟩
  · refine (Nat.lt_pow_succ_log_self (by decide : 1 < 16) M).le.trans_eq ?_
    rw [pow_succ',← size,← mul_assoc,show (16:ℕ)*16 = 256 by norm_num]
  intro j hj
  rw [pow_right_comm (2:ℝ) j 4,show (2:ℝ)^4 = 16 by norm_num]
  constructor
  · have h : j ≤ Nat.log 16 M := hj.trans (Nat.sub_le _ _)
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 16) h).trans lo
  · unfold blockSize patchSize
    push_cast
    rw [← pow_add,Nat.sub_add_cancel hj]

theorem scale_step {M j : ℕ} (hj : j < rootLevel M) :
    blockSize M j = 16*blockSize M (j+1) := by
  unfold blockSize
  rw [← pow_succ',show rootLevel M - (j+1) + 1 = rootLevel M - j by omega]

end Orient.Vib.Block
