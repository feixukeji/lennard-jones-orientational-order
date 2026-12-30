import Order.FrameWindow

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned
open Concrete FrameAverage

def kMin : ℝ := 1/24000
def extent (n : ℕ) := 3*(n:ℝ)

lemma extent_pos {n : ℕ} (hn : 1 ≤ n) : 0 < extent n := by
  have : 0 < n := hn
  unfold extent
  positivity

lemma kMin_pos : 0 < kMin := by unfold kMin; positivity

lemma grid_size {n : ℕ} (hn : 1 ≤ n) : (Fintype.card (Grid n):ℝ) ≤ 121*extent n^2 := by
  rw [Fintype.card_coe]
  refine (ball_card _).trans ?_
  push_cast
  rw [show (121:ℝ)*extent n^2 = (11*extent n)^2 by ring]
  apply pow_le_pow_left₀ (by positivity)
  unfold extent
  linarith only [show (1:ℝ) ≤ n by exact_mod_cast hn]

variable {n : ℕ} {V : Grid n → Plane} {z : Plane}

def normalizedKernel (hn : 1 ≤ n) (w : Grid n → ℝ)
    (nn : ∀ i, 0 ≤ w i) (le : ∀ i, w i ≤ extent n)
    (size : kMin*extent n^3 ≤ ∑ i, w i)
    (small : kernelCost * FrameAverage.error V z ≤ extent n^2/4) :
    Kernel V z (extent n) kernelCost where
  w := normalize w
  mass := FrameAverage.normalized ((mul_pos kMin_pos (pow_pos (extent_pos hn) _)).trans_le size)
  square := (normalized_sq (extent_pos hn) kMin_pos nn le size).trans (by
    unfold kMin kernelCost; norm_num)
  small := small

lemma weight_abs {m : ℕ} (le : m ≤ 3*n) (v : Lattice) (i : Grid n) :
    |weights n m v i| ≤ extent n := by
  rw [weights,abs_of_nonneg (weight_bound ..).1]
  exact (weight_bound ..).2.trans (by unfold extent; exact_mod_cast le)

lemma kernel_mass {m : ℕ} (le : n ≤ 3*m) :
    kMin*extent n^3 ≤ ∑ v ∈ ball m, weight m v := by
  refine le_trans ?_ (weight_mass m)
  have h : extent n ≤ 9*(m:ℝ) := by
    unfold extent
    linarith only [show (n:ℝ) ≤ 3*m by exact_mod_cast le]
  have b := pow_le_pow_left₀ (show 0 ≤ extent n by unfold extent; positivity) h 3
  unfold kMin
  linarith only [b,show 0 ≤ (m:ℝ)^3 by positivity]

lemma kernel_change {m : ℕ} (hn : 1 ≤ n) (le : m ≤ 3*n) (gap : |(m:ℝ)-n| ≤ 1)
    (a : kMin * extent n^3 ≤ ∑ i, weights n n 0 i)
    (b : kMin * extent n^3 ≤ ∑ i, weights n m (eu 0) i) :
    (∑ i, (normalize (weights n n 0) i - normalize (weights n m (eu 0)) i)^2) *
      extent n^4 ≤ kernelCost := by
  have change (i : Grid n) :
      |weights n n 0 i - weights n m (eu 0) i| ≤ 2 := by
    rw [weights,weights,abs_sub_comm]
    refine (weight_gap ..).trans ?_
    rw [sub_sub_sub_cancel_left,zero_sub,hex_neg,show hex (eu 0) = 1 by decide]
    push_cast
    linarith only [gap]
  have h := normalized_diff_sq (extent_pos hn) kMin_pos (by norm_num : (0:ℝ) < 121)
    (by norm_num : (0:ℝ) ≤ 2) (grid_size hn) a b (weight_abs le _) change
  exact h.trans (by unfold kMin kernelCost; norm_num)

lemma small_scatter {C q : ℝ} (hc : 0 < C)
    (hq : kernelCost*fitCost C*625*q^2 ≤ 1) {D : ℝ} (d : D ≤ 625*(n:ℝ)^2*q^2)
    (e : FrameAverage.error V z ≤ fitCost C * D) :
    kernelCost * FrameAverage.error V z ≤ extent n^2/4 := by
  have p := kernelCost_pos
  have f : 0 < fitCost C := by unfold fitCost; positivity
  refine (mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left d f.le)) p.le).trans ?_
  unfold extent
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]

end Orient.Vib.Pinned
