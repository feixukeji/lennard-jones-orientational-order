import Order.EdgeAlgebra

noncomputable section
open LJ Set
namespace Orient.Vib.Mod
open Concrete FinVol

theorem mean_derivative {M : ℕ} {J : Set ℝ} (cv : Convex ℝ J) (F : ℝ × Field M → ℝ)
    (sm : ∀ x ∈ J, ∀ u, ContDiffAt ℝ 2 F (x,u))
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (u v : Field M) (w : ℝ × Field M) :
    ∃ z ∈ J, ∃ r : Field M, edges r ≤ 2*(edges u+edges v) ∧
      fderiv ℝ F (y,v) w - fderiv ℝ F (x,u) w =
        D₂ F (z,r) (y-x,v-u) w := by
  let P (t : ℝ) := (x, u) + t • (y - x, v - u)
  have mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (P t).1 ∈ J := by
    change x + t * (y - x) ∈ J
    rw [show x + t * (y - x) = (1-t) • x + t • y by simp only [smul_eq_mul]; ring]
    exact cv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  let g (t : ℝ) := fderiv ℝ F (P t) w
  let G (t : ℝ) := D₂ F (P t) (y - x, v - u) w
  have der (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (G t) t := by
    have hF : ContDiffAt ℝ 2 F (P t) := sm _ (mem t ht) _
    have d := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have path := d.hasFDerivAt.comp_hasDerivAt t (Line.affine (x, u) (y - x, v - u) t)
    simpa only [map_zero, add_zero] using! path.clm_apply (hasDerivAt_const t w)
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope g G zero_lt_one
    (fun t h => (der t h).continuousAt.continuousWithinAt) (fun t h => der t (Ioo_subset_Icc_self h))
  refine ⟨(P t).1, mem t (Ioo_subset_Icc_self ht), (P t).2, ?_, ?_⟩
  · change edges (u + t • (v - u)) ≤ _
    rw [show u + t • (v - u) = (1-t) • u - (-t) • v by module]
    refine (edges_sub _ _).trans ?_
    rw [edges_smul, edges_smul, neg_sq]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (edges_nn u)
        (pow_le_one₀ (sub_nonneg.mpr ht.2.le) (sub_le_self _ ht.1.le)))
      (mul_le_of_le_one_left (edges_nn v) (pow_le_one₀ ht.1.le ht.2.le))) (by norm_num)
  · have left : P 0 = (x, u) := by simp [P]
    have right : P 1 = (y, v) := by
      change (x, u) + (1 : ℝ) • ((y, v) - (x, u)) = _
      rw [one_smul, add_sub_cancel]
    simpa only [g, G, left, right, sub_zero, div_one] using eq.symm

end Orient.Vib.Mod
