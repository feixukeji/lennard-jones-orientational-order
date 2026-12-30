import Order.ChangeValue

/-! Two elementary bounds for the smooth part of a torus model and
the normalization of a Gaussian comparison with one anchor per row. -/
noncomputable section
open LJ MeasureTheory Real Finset
namespace Orient.Vib.Mod
open Concrete FinVol

variable {M : ℕ} {a : Params} {U : Correction} {x c C : ℝ}

theorem Valid.quadratic (p : Valid a U x c C M) (u : Field M) :
    c*edges u/2 ≤ smoothEnergy a U x u ∧ smoothEnergy a U x u ≤ 6*C*squares u := by
  have m := p.margin
  have reg := p.reg.choose_spec
  have s := (smooth_energy m reg M).of_le (m := 2) (by norm_num)
  have lower := support_lower s 0 u (B := c*edges u) (fun y => (p.forms.bound y u).1)
  simp only [energy_origin m,stationary_origin m reg,zero_apply,zero_add] at lower
  refine ⟨lower,?_⟩
  have bound (w v : Field M) : |D₂ (smoothEnergy a U x) w v v| ≤ C*edges v := by
    rw [abs_of_nonneg ((mul_nonneg p.forms.lo.le (edges_nn v)).trans (p.forms.bound w v).1)]
    exact (p.forms.bound w v).2
  have h := (control_energy s p.forms.hi.le (energy_origin m _ _) (stationary_origin m reg _)
    bound u 0).1
  exact ((le_abs_self _).trans h).trans (by
    linarith only [mul_le_mul_of_nonneg_left (edges_bound u) p.forms.hi.le])

lemma count_sites (M : ℕ) : (Fintype.card (Sites M):ℝ) = sites M := by
  simp [Sites,sites,pow_two]

def rowCost (c : ℝ) := |log (π/(c/2))| + (|log (2*π)|+2)

lemma row_log (hm : 0 < M) (hc : 0 < c) (f : Sites M → Sites M)
    (size : (univ.filter fun i => f i = i).card = M) :
    log (∏ i, if f i = i then π/startMass M else π/(c/2)) ≤ rowCost c*sites M := by
  let K := |log (π/(c/2))|
  let A := |log (2*π)|+2
  have step : log (π/startMass M) ≤ A*M := by
    have e : π/startMass M = (2*π)*(M:ℝ)^2 := by unfold startMass; field_simp
    rw [e,log_mul (by positivity) (by positivity),log_pow]
    push_cast
    have r : 1 ≤ (M:ℝ) := by exact_mod_cast hm
    unfold A
    linarith only [le_abs_self (log (2*π)),le_mul_of_one_le_right (abs_nonneg (log (2*π))) r,
      log_le_sub_one_of_pos (by positivity : 0 < (M:ℝ))]
  have pt : 0 < startMass M := by unfold startMass; positivity
  rw [log_prod (by intro i _; split <;> exact ne_of_gt (by positivity))]
  refine le_trans (b := ∑ i, (K + if f i = i then A*M else 0)) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    split
    · exact step.trans (le_add_of_nonneg_left (abs_nonneg _))
    exact (le_abs_self _).trans_eq (add_zero _).symm
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,size,nsmul_eq_mul,nsmul_eq_mul,
    card_univ,count_sites]
  change sites M*K + M*(A*M) ≤ (K+A)*sites M
  unfold sites
  exact le_of_eq (by ring)

lemma unit_log_lower {w : Field M → ℝ} (hw : Weight w) (hm : 0 < M)
    (box : MeasurableSet {u : Field M | ∀ i, ‖u i‖ ≤ 1})
    (size : 1 ≤ volume.real {u : Field M | ∀ i, ‖u i‖ ≤ 1})
    (fin : volume {u : Field M | ∀ i, ‖u i‖ ≤ 1} ≠ ⊤)
    {D : ℝ} (h : ∀ u, (∀ i, ‖u i‖ ≤ 1) → exp (-D) ≤ weighted w (startMass M) u) :
    -D ≤ log (partition w (startMass M)) := by
  let S := {u : Field M | ∀ i, ‖u i‖ ≤ 1}
  have ht : 0 < startMass M := by unfold startMass; positivity
  have int := hw.integrable ht
  apply (le_log_iff_exp_le (hw.pos ht)).mpr
  calc
    _ ≤ volume.real S * exp (-D) := le_mul_of_one_le_left (exp_pos _).le size
    _ = ∫ _ in S, exp (-D) := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ u in S, weighted w (startMass M) u :=
      setIntegral_mono_on (integrableOn_const fin) int.integrableOn box h
    _ ≤ _ := setIntegral_le_integral int (.of_forall (hw.nn _))

end Orient.Vib.Mod
