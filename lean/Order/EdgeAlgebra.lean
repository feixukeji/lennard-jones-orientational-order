import Order.DirectionalEnergy

noncomputable section
open LJ Finset
namespace Orient.Vib.Mod
open Concrete

variable {M : ℕ}

lemma edges_smul (u : Field M) (t : ℝ) :
    edges (t • u) = t^2 * edges u := by
  have d (v : Lattice) (i : Sites M) :
      ‖periodic (t • u) i v-(t • u) i‖^2 = t^2*‖periodic u i v-u i‖^2 := by
    change ‖relative i (t • u) v‖^2 = _
    rw [relative_smul,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    rfl
  simp only [edges,orbit,d,← mul_sum,mul_add]

lemma edges_sub (u v : Field M) : edges (u-v) ≤ 2*(edges u+edges v) := by
  have d (w : Lattice) :
      ∑ i, ‖periodic (u-v) i w-(u-v) i‖^2 ≤
      2*((∑ i, ‖periodic u i w-u i‖^2) + ∑ i, ‖periodic v i w-v i‖^2) := by
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have m : 0 < M := (Nat.zero_le _).trans_lt i.1.isLt
    simp only [periodic,dite_eq_left m,Pi.sub_apply]
    rw [sub_sub_sub_comm]
    rw [mul_add]
    exact sub_sq _ _
  unfold edges orbit
  linarith only [d e,d (R e),d (R (R e))]

lemma control_force {F : Field M → ℝ} {C : ℝ} (s : ContDiff ℝ 2 F) (hc : 0 ≤ C)
    (orig : F 0 = 0) (d : fderiv ℝ F 0 = 0) (b : ∀ u v, |D₂ F u v v| ≤ C*edges v)
    (u v : Field M) (t : ℝ) :
    |t| * |fderiv ℝ F u v| ≤ C*(t^2*edges u+edges v) := by
  by_cases h : t = 0
  · simp only [h,abs_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_add]
    exact mul_nonneg hc (edges_nn _)
  have e := (control_energy s hc orig d b u (t⁻¹ • v)).2
  rw [map_smul,smul_eq_mul,abs_mul,abs_inv,edges_smul] at e
  calc
    _ = t^2*(|t|⁻¹ * |fderiv ℝ F u v|) := by
      rw [← sq_abs t]
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans_eq (by field_simp)

end Orient.Vib.Mod
