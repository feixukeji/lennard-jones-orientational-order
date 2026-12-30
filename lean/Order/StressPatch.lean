import Order.AngleWindow

/-! A deterministic allowance at each root, simultaneous for every
endpoint of a list. We use the logarithmic point estimate on both the
coordinate error and the transported first column. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Wedge

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {N : ℕ}

def patchFactor (N : ℕ) := 32*(1+log (1+3*(N:ℝ)))

def patchBill (a : G.Angles) (s : G.Sites) (N : ℕ) :=
  patchFactor N * (patchEnergy (G.chartError a s) (3*N) +
    4*((1+G.distance s)^2 * patchEnergy (G.columnsAt a s) (3*N)))

lemma patchFactor_pos (N : ℕ) : 0 < patchFactor N := by
  have h : 0 ≤ log (1+3*(N:ℝ)) := log_nonneg (le_add_of_nonneg_right (by positivity))
  unfold patchFactor
  positivity

lemma patchBill_nn (a : G.Angles) (s : G.Sites) (N : ℕ) : 0 ≤ G.patchBill a s N :=
  mul_nonneg (patchFactor_pos N).le (add_nonneg (patchEnergy_nn ..)
    (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (patchEnergy_nn ..))))

lemma chartError_zero (a : G.Angles) (s : G.Sites) : G.chartError a s 0 = 0 := by
  simp only [chartError,Pi.sub_apply,Function.comp_apply,offset_zero,map_zero,triPoint_zero,sub_zero]

lemma patch_offsets (a : G.Angles) (s : G.Sites) {v u : Lattice}
    (hv : hex v ≤ N) (hu : hex u ≤ N) :
    ‖G.chartError a s v‖^2 +
      (1+G.distance s)^2 * G.siteTurn a s (move G.frame u s)^2 ≤ G.patchBill a s N := by
  have first := patch_log (G.chartError a s) hv
  rw [G.chartError_zero,sub_zero] at first
  have turn := pow_le_pow_left₀ (abs_nonneg _) (G.turn_le a s (move G.frame u s)) 2
  rw [sq_abs,mul_pow,show (2:ℝ)^2 = 4 by norm_num] at turn
  have second : G.siteTurn a s (move G.frame u s)^2 ≤
      4*(patchFactor N*patchEnergy (G.columnsAt a s) (3*N)) :=
    turn.trans (mul_le_mul_of_nonneg_left (patch_log (G.columnsAt a s) hu) (by norm_num))
  rw [patchBill,mul_add]
  exact add_le_add first ((mul_le_mul_of_nonneg_left second (sq_nonneg _)).trans_eq (by ring))

lemma patch_offset (a : G.Angles) (s : G.Sites) {v : Lattice} (hv : hex v ≤ N) :
    ‖G.chartError a s v‖^2 ≤ G.patchBill a s N :=
  (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (G.patch_offsets a s hv hv)

lemma patch_twist (a : G.Angles) (s : G.Sites) {v : Lattice} (hv : hex v ≤ N) :
    (1+G.distance s)^2 * G.siteTurn a s (move G.frame v s)^2 ≤ G.patchBill a s N :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans (G.patch_offsets a s hv hv)

end Orient.Vib.Pinned.Net
