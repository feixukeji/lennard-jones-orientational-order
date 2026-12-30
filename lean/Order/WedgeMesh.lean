import Order.Wedge

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Wedge

def grid (x d u : Plane) (j i : ℕ) := x + (j:ℝ) • d + (i:ℝ) • u

lemma mesh_sep {d : Plane} {l : ℝ} (hd : l/32 ≤ ‖d‖)
    (x : Plane) (i j : ℕ × ℕ) (ne : i ≠ j) :
    l/32 ≤ ‖grid x d (rotJ d) i.1 i.2 - grid x d (rotJ d) j.1 j.2‖ := by
  have gap (a b : ℕ) (h : a ≠ b) : 1 ≤ ((a:ℝ)-b)^2 := by
    have nz : (a:ℤ) - b ≠ 0 := by omega
    apply (one_le_sq_iff_one_le_abs _).mpr
    exact_mod_cast Int.one_le_abs nz
  have lower : 1 ≤ ((i.1:ℝ)-j.1)^2 + ((i.2:ℝ)-j.2)^2 := by
    by_cases h : i.1 = j.1
    · exact le_add_of_nonneg_of_le (sq_nonneg _) (gap _ _ (fun e => ne (Prod.ext h e)))
    exact le_add_of_le_of_nonneg (gap _ _ h) (sq_nonneg _)
  refine hd.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [grid, grid, add_sub_add_comm, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul]
  refine (le_mul_of_one_le_left (sq_nonneg ‖d‖) lower).trans_eq ?_
  simp only [norm_sq_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    rotJ_apply0, rotJ_apply1]
  ring

lemma join_grid {x z : Plane} {l : ℝ} (hl : 0 < l) (dist : l/2 ≤ ‖z-x‖) :
    ∃ (n : ℕ) (d : Plane), 1 ≤ n ∧ (n:ℝ) ≤ 10*‖z-x‖/l ∧
      l/32 ≤ ‖d‖ ∧ ‖d‖ ≤ l/8 ∧
      (∀ i, grid x d (rotJ d) n i = grid z (-d) (rotJ d) n i) ∧
      (n:ℝ)*‖d‖ ≤ ‖z-x‖ := by
  let n := ⌈8*‖z-x‖/l⌉₊
  let d := (2*(n:ℝ))⁻¹ • (z-x)
  have pos := (half_pos hl).trans_le dist
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity : 0 < 8*‖z-x‖/l)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have lower : 8*‖z-x‖ ≤ (n:ℝ)*l := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have upper : (n:ℝ) ≤ 10*‖z-x‖/l := by
    calc
      (n:ℝ) ≤ 8*‖z-x‖/l + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ = (8*‖z-x‖+l)/l := by rw [add_div, div_self hl.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [dist]) hl.le
  have span : (2*(n:ℝ)) • d = z-x := smul_inv_smul₀ (by positivity : (2:ℝ)*n ≠ 0) _
  have len := congrArg norm span
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at len
  refine ⟨n, d, hn, upper, ?_, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ np
    linarith only [(le_div_iff₀ hl).mp upper, len, pos]
  · apply le_of_mul_le_mul_left _ np
    linarith only [lower, len, pos]
  · intro i
    rw [two_mul, add_smul] at span
    rw [grid, grid, smul_neg, sub_eq_iff_eq_add.mp span.symm]
    abel
  · linarith only [len, pos]

end Orient.Vib.Wedge
