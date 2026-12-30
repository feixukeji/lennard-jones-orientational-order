import Order.WedgeMesh

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Wedge

lemma reverse_sep {d : Plane} {l : ℝ} (hd : l/32 ≤ ‖d‖)
    (x : Plane) (i j : ℕ × ℕ) (ne : i ≠ j) :
    l/32 ≤ ‖grid x (-d) (rotJ d) i.1 i.2 - grid x (-d) (rotJ d) j.1 j.2‖ := by
  have distinct : (j.1, i.2) ≠ (i.1, j.2) := by
    intro eq
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj eq
    exact ne (Prod.ext h₁.symm h₂)
  refine (mesh_sep hd x (j.1, i.2) (i.1, j.2) distinct).trans_eq ?_
  congr 1
  simp only [grid, smul_neg]
  abel

lemma grid_steps {d u : Plane} {l : ℝ} (hd : ‖d‖ ≤ l/8) (hu : ‖u‖ = ‖d‖)
    (x : Plane) (j i : ℕ) :
    ‖grid x d u (j+1) i - grid x d u j i‖ ≤ l/4 ∧
    ‖grid x d u (j+1) (i+1) - grid x d u j i‖ ≤ l/4 := by
  have straight : grid x d u (j+1) i - grid x d u j i = d := by
    simp only [grid, Nat.cast_succ, add_smul, one_smul]
    abel
  have diagonal : grid x d u (j+1) (i+1) - grid x d u j i = d + u := by
    simp only [grid, Nat.cast_succ, add_smul, one_smul]
    abel
  rw [straight, diagonal]
  exact ⟨by linarith only [hd, norm_nonneg d],
    (norm_add_le d u).trans (by linarith only [hd, hu])⟩

lemma grid_radius {d u : Plane} (hu : ‖u‖ = ‖d‖) (x : Plane) {n : ℕ}
    {w : ℕ × ℕ} (hw : w ∈ wedge n) :
    ‖grid x d u w.1 w.2 - x‖ ≤ 2*n*‖d‖ := by
  rcases w with ⟨j, i⟩
  obtain ⟨hj, hi⟩ := wedge_mem.mp hw
  have bound : (j:ℝ) + i ≤ 2*n := by exact_mod_cast (show j + i ≤ 2*n by omega)
  rw [grid, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), hu, ← add_mul]
  exact mul_le_mul_of_nonneg_right bound (norm_nonneg _)

end Orient.Vib.Wedge
