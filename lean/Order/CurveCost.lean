import Order.MotionPressure

noncomputable section
open LJ Real Filter Topology
namespace Orient.Vib.Mod

lemma curve_line {F : Plane → ℝ} {x f : ℝ → Plane} {u : Plane}
    (sm : ContDiff ℝ 2 F)
    (dx : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (f t) t) (df : HasDerivAt f u 0) :
    Line (fun t => F (x t)) (fderiv ℝ F (x 0) (f 0))
      (D₂ F (x 0) (f 0) (f 0) + fderiv ℝ F (x 0) u) := by
  have first : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => F (x s)) (fderiv ℝ F (x t) (f t)) t :=
    dx.mono fun t ht => (sm.differentiable (by norm_num) (x t)).hasFDerivAt.comp_hasDerivAt t ht
  refine ⟨first.mono fun _ h => h.differentiableAt, first.self_of_nhds, ?_⟩
  have d := (sm.fderiv_right (m := 1) (by norm_num)).differentiable_one (x 0)
  have along := d.hasFDerivAt.comp_hasDerivAt 0 dx.self_of_nhds
  exact (along.clm_apply df).congr_of_eventuallyEq (first.mono fun _ h => h.deriv)

lemma curve_cost {F : Plane → ℝ} {x f : ℝ → Plane} {u : Plane}
    {B M Q D A : ℝ} (sm : ContDiff ℝ 2 F)
    (dx : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (f t) t) (df : HasDerivAt f u 0)
    (hb : 0 ≤ B) (hm : 0 ≤ M) (hq : 0 ≤ Q) (hd : 0 ≤ D) (ha : 0 ≤ A)
    (val : ∀ q, |F q| ≤ B*‖q‖^2)
    (force : ∀ q v, |fderiv ℝ F q v| ≤ B*‖q‖*‖v‖)
    (hess : ∀ q v, |D₂ F q v v| ≤ B*‖v‖^2)
    (start : ‖x 0‖ ≤ M*Q) (speed : ‖f 0‖ ≤ M*D)
    (acc : ‖u‖ ≤ 2*A*(M*D)) (rel : A*Q ≤ D) :
    ∃ d e, Line (fun t => F (x t)) d e ∧ |F (x 0)| ≤ B*M^2*Q^2 ∧
      |d| ≤ B*M^2*Q*D ∧ |e| ≤ 3*B*M^2*D^2 := by
  refine ⟨_, _, curve_line sm dx df, ?_, ?_, ?_⟩
  · exact (val _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) start 2) hb).trans_eq (by ring))
  · exact (force _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left start hb)
      speed (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have quad := (hess (x 0) (f 0)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) speed 2) hb)
  have linear : |fderiv ℝ F (x 0) u| ≤ B*(M*Q)*(2*A*(M*D)) := by
    refine (force _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left acc (by positivity : 0 ≤ B*‖x 0‖)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left start hb) (by positivity))
  refine (abs_add_le _ _).trans ((add_le_add quad linear).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left rel (by positivity : 0 ≤ 2*B*M^2*D)]

end Orient.Vib.Mod
