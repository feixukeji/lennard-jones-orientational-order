import Orient.Vib.Mod.Segment

/-! Average Hessians on the common displacement space. The chord may
have distinct base fields, including two wall vectors in `Vec 4`. -/
noncomputable section
open MeasureTheory Set Real Orient.Vib.FinVol
namespace Orient.Vib.Mod

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def line (x y : E) (s : ℝ) := y+s • (x-y)

def avgH (F : E → ℝ) (x y : E) :=
  ∫ t in Icc (0:ℝ) 1, D₂ F (line x y t)

private lemma eval_integral {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ → E →L[ℝ] G) (h : Continuous f) (v : E) :
    (∫ t in Icc (0:ℝ) 1, f t) v = ∫ t in Icc (0:ℝ) 1, f t v := by
  have q : Integrable f (volume.restrict (Icc (0:ℝ) 1)) := h.integrableOn_Icc
  exact ContinuousLinearMap.integral_apply q v

variable {F : E → ℝ} (hf : ContDiff ℝ 2 F) (x y : E)
include hf

lemma avgH_apply (u v : E) :
    avgH F x y u v = ∫ t in Icc (0:ℝ) 1, D₂ F (line x y t) u v := by
  have a : Continuous fun t => D₂ F (line x y t) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).comp
      (by unfold line; fun_prop)
  have b : Continuous fun t => D₂ F (line x y t) u := a.clm_apply continuous_const
  rw [avgH,eval_integral _ a,eval_integral _ b]

lemma avgH_symm (u v : E) : avgH F x y u v = avgH F x y v u := by
  rw [avgH_apply hf,avgH_apply hf]
  exact integral_congr_ae (.of_forall fun t =>
    (hf.contDiffAt (x := line x y t)).isSymmSndFDerivAt (by simp) u v)

lemma avgH_drive (v : E) :
    avgH F x y (x-y) v = fderiv ℝ F x v - fderiv ℝ F y v := by
  have a := hf.fderiv_right (m := 1) (by norm_num)
  have h (t) : HasDerivAt (fun s => fderiv ℝ F (line x y s) v)
      (D₂ F (line x y t) (x-y) v) t := by
    have e := (a.differentiable_one _).hasFDerivAt.comp_hasDerivAt t (Line.affine y (x-y) t)
    simpa only [map_zero,add_zero] using! e.clm_apply (hasDerivAt_const t v)
  have c : Continuous fun t => D₂ F (line x y t) (x-y) v :=
    (((a.continuous_fderiv one_ne_zero).comp (by unfold line; fun_prop :
      Continuous (line x y))).clm_apply continuous_const).clm_apply continuous_const
  rw [avgH_apply hf,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (c.intervalIntegrable _ _)]
  simp [line]

lemma avgH_bounds {a b : ℝ} (v : E) (h : ∀ t ∈ Icc (0:ℝ) 1,
    D₂ F (line x y t) v v ∈ Icc a b) : avgH F x y v v ∈ Icc a b := by
  have c := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have g : Continuous fun t => D₂ F (line x y t) v v :=
    ((c.comp (by unfold line; fun_prop : Continuous (line x y))).clm_apply
      continuous_const).clm_apply continuous_const
  rw [avgH_apply hf]
  have q (r : ℝ) : (∫ _ in Icc (0:ℝ) 1, r) = r := by simp [volume_real_Icc]
  constructor
  · exact (q a).symm.trans_le (integral_mono_ae (integrableOn_const (by simp [volume_Icc]))
      g.integrableOn_Icc ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (h t ht).1))
  exact (integral_mono_ae g.integrableOn_Icc (integrableOn_const (by simp [volume_Icc]))
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (h t ht).2)).trans_eq (q b)

omit hf

lemma avg_wall (n : ℕ) (x y v : Vec 4) :
    avgH (penalty (Radial.join n)) x y v v ∈ Icc 0
      (280*(Radial.strength (Radial.join n) ‖x‖+Radial.strength (Radial.join n) ‖y‖)*‖v‖^2) := by
  apply avgH_bounds (penalty_smooth (Radial.join_mem n))
  intro t ht
  rw [show line x y t = (1-t) • y+t • x by unfold line; module,add_comm (Radial.strength _ _)]
  exact chord_hessian (Radial.join_mem n) ht y x v

lemma avg_wall_entry (n : ℕ) (x y : Vec 4) {u v : Vec 4} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |avgH (penalty (Radial.join n)) x y u v| ≤
      560*(Radial.strength (Radial.join n) ‖x‖+Radial.strength (Radial.join n) ‖y‖) := by
  let A := avgH (penalty (Radial.join n)) x y
  let c := Radial.strength (Radial.join n) ‖x‖+Radial.strength (Radial.join n) ‖y‖
  have b : 0 ≤ c := add_nonneg (Radial.positive (Radial.join_mem n).2 _)
    (Radial.positive (Radial.join_mem n).2 _)
  have e (w : Vec 4) (hw : ‖w‖ ≤ 2) : A w w ∈ Icc 0 (280*c*2^2) :=
    ⟨(avg_wall n x y w).1,(avg_wall n x y w).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity))⟩
  have p := e (u+v) ((norm_add_le _ _).trans (by linarith))
  have q := e (u-v) ((norm_sub_le _ _).trans (by linarith))
  have g : A v u = A u v := avgH_symm (penalty_smooth (Radial.join_mem n)) x y v u
  simp only [mem_Icc,map_add,map_sub,add_apply,sub_apply,g] at p q
  change |A u v| ≤ 560*c
  rw [abs_le]
  constructor <;> linarith

end Orient.Vib.Mod
