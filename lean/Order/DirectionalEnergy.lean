import Order.SmallLists

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete

private lemma edges_parallelogram {M : ℕ} (u v : Field M) :
    edges (u + v) + edges (u - v) = 2 * (edges u + edges v) := by
  have dir (w : Lattice) :
      (∑ i, ‖periodic (u + v) i w - (u + v) i‖^2) +
        (∑ i, ‖periodic (u - v) i w - (u - v) i‖^2) =
      2 * ((∑ i, ‖periodic u i w - u i‖^2) + ∑ i, ‖periodic v i w - v i‖^2) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hm : 0 < M := (Nat.zero_le _).trans_lt i.1.isLt
    simp only [periodic, dite_eq_left hm, Pi.add_apply, Pi.sub_apply]
    rw [add_sub_add_comm, sub_sub_sub_comm]
    exact parallelogram_law_with_norm ℝ _ _
  unfold edges orbit
  linarith only [dir e, dir (R e), dir (R (R e))]

theorem control_energy {M : ℕ} {F : Field M → ℝ} {A : ℝ}
    (s : ContDiff ℝ 2 F) (ha : 0 ≤ A) (orig : F 0 = 0) (d : fderiv ℝ F 0 = 0)
    (b : ∀ u v, |D₂ F u v v| ≤ A*edges v) (u v : Field M) :
    |F u| ≤ A*edges u/2 ∧
    |fderiv ℝ F u v| ≤ A*(edges u + edges v) := by
  constructor
  · have lo := support_lower s 0 u (B := -(A * edges u)) (fun x => (abs_le.mp (b x u)).1)
    have neg : fderiv ℝ (-F) = -fderiv ℝ F := funext fun _ => fderiv_neg
    have hi := support_lower (f := -F) s.neg 0 u (B := -(A * edges u)) (fun x => by
      unfold D₂
      rw [neg, fderiv_neg]
      exact neg_le_neg (abs_le.mp (b x u)).2)
    simp only [fderiv_neg, Pi.neg_apply, d, orig, neg_zero, zero_apply, zero_add] at lo hi
    exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩
  have mixed (w : Field M) : |D₂ F w u v| ≤ A * (edges u + edges v) / 2 := by
    have sym : ∀ x y, D₂ F w x y = D₂ F w y x := s.contDiffAt.isSymmSndFDerivAt (by simp)
    have pol : D₂ F w (u + v) (u + v) - D₂ F w (u - v) (u - v) = 4 * D₂ F w u v := by
      simp only [map_add, map_sub, add_apply, sub_apply, sym v u]
      ring
    have h := (abs_sub _ _).trans (add_le_add (b w (u + v)) (b w (u - v)))
    rw [pol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← mul_add,
      edges_parallelogram] at h
    linarith only [h]
  let g (t : ℝ) := fderiv ℝ F (t • u) v
  let G (t : ℝ) := D₂ F (t • u) u v
  have der (t : ℝ) : HasDerivAt g (G t) t := by
    have path : HasDerivAt (fun x : ℝ => x • u) u t := by
      simpa only [zero_add] using Line.affine (0 : Field M) u t
    have a := ((s.fderiv_right (m := 1) (by norm_num)).differentiable_one
      (t • u)).hasFDerivAt.comp_hasDerivAt t path
    simpa only [map_zero, add_zero] using! a.clm_apply (hasDerivAt_const t v)
  obtain ⟨t, _, eq⟩ := exists_hasDerivAt_eq_slope g G zero_lt_one
    (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => der t)
  have at_t : D₂ F (t • u) u v = fderiv ℝ F u v := by simpa [G, g, d] using eq
  rw [← at_t]
  exact (mixed _).trans (half_le_self (mul_nonneg ha (add_nonneg (edges_nn u) (edges_nn v))))

end Orient.Vib.Mod
