import Orient.Rigid.Projection
import Orient.Rigid.Reduction

/-! Reduction to the modulus estimate for weakly conformal fields. -/
open LJ LJ.Local Set MeasureTheory
noncomputable section
namespace Orient.Rigid

def ModulusEstimate : Prop :=
  ∀ D : Set Plane, Bornology.IsBounded D → IsOpen D → Convex ℝ D →
    ∃ C : ℝ, 0 < C ∧ ∀ H : Plane → Plane, MemLp H 2 (volume.restrict D) → WeakCR D H →
      ∃ c : Plane, ‖c‖ = 1 ∧
        (∫ x in D, ‖H x - c‖^2) ≤ C * ∫ x in D, (‖H x‖-1)^2

private lemma modulus_error (A : Op) (v : Plane) :
    (‖v‖-1)^2 ≤ 2 * ‖row A 0 - v‖^2 + 2 * strain A := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (row A 0) v) 2
  rw [sq_abs] at h
  linarith [unit_error A, sq_nonneg ((‖row A 0‖ - ‖v‖) + (‖row A 0‖ - 1))]

private lemma full_error (A : Op) (v : Plane) (a : ℝ) :
    ‖A-Q a‖^2 ≤ 6 * ‖row A 0 - v‖^2 + 6 * ‖v - row (Q a) 0‖^2 + 8 * strain A := by
  have h := norm_sub_le_norm_sub_add_norm_sub (row A 0) v (row (Q a) 0)
  linarith [loss_le_rows A a, pow_le_pow_left₀ (norm_nonneg _) h 2,
    sq_nonneg (‖row A 0-v‖ - ‖v-row (Q a) 0‖)]

theorem convex_of_modulus (h : ModulusEstimate) : ConvexEstimate := by
  intro D hb ho hc
  obtain ⟨C,hC,h⟩ := h D hb ho hc
  refine ⟨32 + 60*C,by positivity,?_⟩
  rintro f ⟨K,hf⟩
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨H,hH,hcr,herr⟩ := project_gradient hb ho hf
  obtain ⟨c,hc,he⟩ := h H hH hcr
  obtain ⟨a,ha⟩ := row_unit hc
  subst c
  have i₁ : IntegrableOn (fun x => ‖rows f 0 x - H x‖^2) D :=
    ((rows_lp hb ho hf 0).sub hH).norm.integrable_sq
  have i₂ : IntegrableOn (fun x => energy f x) D := energy_integrable hb ho ⟨K,hf⟩
  have i₃ : IntegrableOn (fun x => (‖H x‖-1)^2) D :=
    (hH.norm.sub (memLp_const (1:ℝ))).integrable_sq
  have i₄ : IntegrableOn (fun x => ‖H x - row (Q a) 0‖^2) D :=
    (hH.sub (memLp_const _)).norm.integrable_sq
  have hm := integral_mono i₃ ((i₁.const_mul 2).add (i₂.const_mul 2))
    (fun x => modulus_error (fderiv ℝ f x) (H x))
  simp only [Pi.add_apply, integral_add (i₁.const_mul 2) (i₂.const_mul 2),
    integral_const_mul] at hm
  have hm' : (∫ x in D, (‖H x‖-1)^2) ≤ 10 * ∫ x in D, energy f x := by linarith
  have hs := he.trans (mul_le_mul_of_nonneg_left hm' hC.le)
  have il := loss_integrable hb ho ⟨K,hf⟩ a
  have m := integral_mono il (((i₁.const_mul 6).add (i₄.const_mul 6)).add (i₂.const_mul 8))
    (fun x => full_error (fderiv ℝ f x) (H x) a)
  rw [integral_add' ((i₁.const_mul 6).add (i₄.const_mul 6)) (i₂.const_mul 8),
    integral_add' (i₁.const_mul 6) (i₄.const_mul 6)] at m
  simp only [integral_const_mul] at m
  exact ⟨a,by linarith⟩

theorem rigidity_of_modulus (h : ModulusEstimate) : Rigidity :=
  of_convex (convex_of_modulus h)

end Orient.Rigid
