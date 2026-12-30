import Orient.Rigid.Chain
import Orient.Rigid.Expansion
import Orient.Rigid.Weyl

/-! Sum the oscillation estimates on a bounded open convex set. The
contribution of the displaced values is absorbed using area expansion. -/
open LJ MeasureTheory Metric Set Filter
noncomputable section
namespace Orient.Rigid

variable {D : Set Plane} {F : Plane → ℂ}

private lemma displaced (h : Body D) {g : Plane → ℝ} (hc : ContinuousOn g D)
    (hg : IntegrableOn g D) (hp : ∀ x, 0 ≤ g x) (hz : g 0 = 0) :
    IntegrableOn (fun x => g (destination D x)) D ∧
      4 * (∫ x in D, g (destination D x)) ≤ ∫ x in D, g x := by
  have eq : (fun x => g (destination D x)) =ᵐ[volume.restrict D]
      (outer D).indicator (g ∘ inward D) := by
    filter_upwards [ae_restrict_mem h.op.measurableSet] with x hx
    by_cases hd : depth D x ≤ 1/32
    · rw [indicator_of_mem (show x ∈ outer D from ⟨hx,hd⟩)]
      simp only [destination,hd,ite_true,Function.comp_apply]
    · rw [indicator_of_notMem (show x ∉ outer D from fun he => hd he.2)]
      simp only [destination,hd,ite_false,hz]
  have sub : outer D ⊆ D := inter_subset_left
  obtain ⟨i,e⟩ := h.expansion hc hg hp
  rw [IntegrableOn, integrable_congr eq, integrable_indicator_iff h.outer_meas, IntegrableOn,
    integral_congr_ae eq, integral_indicator h.outer_meas,Measure.restrict_restrict h.outer_meas,
    inter_eq_self_of_subset_left sub]
  exact ⟨i,e⟩

private lemma norm_int (h : Body D) (hf : MemLp F 2 (volume.restrict D)) (c : ℂ) :
    IntegrableOn (fun x => dist (F x) c ^ 2) D := by
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr h.bdd.measure_lt_top.ne
  simp_rw [dist_eq_norm]
  exact (hf.sub (memLp_const c)).norm.integrable_sq

private lemma err_integrable (h : Body D) (hf : MemLp F 2 (volume.restrict D)) :
    IntegrableOn (errSq F) D := by
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr h.bdd.measure_lt_top.ne
  exact (hf.norm.sub (memLp_const (1:ℝ))).integrable_sq

private lemma sqdist (p q r : ℂ) :
    dist p r ^ 2 ≤ 2 * dist p q ^ 2 + 2 * dist q r ^ 2 := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle p q r) 2
  linarith [sq_nonneg (dist p q - dist q r)]

theorem control_center (h : Body D) : ∃ C : ℝ, 0 < C ∧
    ∀ F : Plane → ℂ, MemLp F 2 (volume.restrict D) → Hol F D →
    (∫ x in D, dist (F x) (F 0)^2) ≤ C * ∫ x in D, errSq F x := by
  obtain ⟨a,R,ha,ha',hR,travel,hl⟩ := h.constants
  obtain ⟨n,hn⟩ := exists_nat_gt (R/a)
  let B := 2*(R+6)
  let L := (n:ℝ)^2 * stepCost a
  have hB : 0 < B := by unfold B; linarith
  have hn' : 0 < (n:ℝ) := lt_trans (div_pos (by linarith) ha) hn
  have hL : 0 < L := mul_pos (by positivity) (stepCost_pos ha)
  have hA := area_pos
  refine ⟨4*L*(B^2*area₁),by positivity,?_⟩
  intro F hp hf
  let g := fun x => dist (F x) (F 0)^2
  let w := fun x => ∫ y in D, weight D B (errSq F) x y
  have ig : IntegrableOn g D := norm_int h hp _
  have cg : ContinuousOn g D := by
    simp only [g,dist_eq_norm]
    exact (hf.cont.sub continuousOn_const).norm.pow 2
  obtain ⟨id',hd⟩ := displaced h cg ig (fun _ => sq_nonneg _) (by simp [g])
  obtain ⟨ae, iw, hw⟩ := weight_integral h hB (err_integrable h hp) (fun _ => sq_nonneg _)
  have dom : ∀ᵐ x ∂volume.restrict D, g x ≤ (2*L)*w x + 2*g (destination D x) := by
    filter_upwards [ae, ae_restrict_mem h.op.measurableSet] with x ix hx
    have h₁ : dist (F x) (F (destination D x))^2 ≤ L * w x :=
      chain_estimate h hf ha ha' hR hl hx (travel x hx) ix hn.le
    refine (sqdist _ (F (destination D x)) _).trans ?_
    rw [mul_assoc]
    exact add_le_add (by gcongr) le_rfl
  have bound := integral_mono_ae ig ((iw.const_mul (2*L)).add (id'.const_mul 2)) dom
  rw [integral_add' (iw.const_mul (2*L)) (id'.const_mul 2),
    integral_const_mul,integral_const_mul] at bound
  change (∫ x in D, g x) ≤ _
  linarith [mul_le_mul_of_nonneg_left hw hL.le]

private lemma unit_adjust (u v : ℂ) :
    ∀ c : ℂ, dist v c = |‖v‖-1| →
    dist u c ^ 2 ≤ 8 * dist u v ^ 2 + 2 * (‖u‖-1)^2 := by
  intro c hc
  have h := abs_norm_sub_norm_le v u
  rw [← dist_eq_norm,dist_comm] at h
  have h' : dist u c ≤ 2 * dist u v + |‖u‖-1| := by
    have h₁ := abs_add_le (‖v‖-‖u‖) (‖u‖-1)
    rw [sub_add_sub_cancel] at h₁
    linarith [dist_triangle u v c]
  have he := sq_nonneg (2*dist u v - |‖u‖-1|)
  linarith [pow_le_pow_left₀ dist_nonneg h' 2, sq_abs (‖u‖-1)]

theorem control_unit (h : Body D) : ∃ C : ℝ, 0 < C ∧
    ∀ F : Plane → ℂ, MemLp F 2 (volume.restrict D) → Hol F D →
      ∃ c : ℂ, ‖c‖ = 1 ∧ (∫ x in D, dist (F x) c^2) ≤ C * ∫ x in D, errSq F x := by
  obtain ⟨C,hC,h₀⟩ := control_center h
  refine ⟨8*C+2,by positivity,?_⟩
  intro F hp hf
  let c := Complex.exp ((F 0).arg * Complex.I)
  have hc : ‖c‖ = 1 := by simp [c,Complex.norm_exp]
  have he : dist (F 0) c = |‖F 0‖-1| := by
    have e : ‖F 0‖ • c = F 0 := by
      rw [Complex.real_smul]
      exact Complex.norm_mul_exp_arg_mul_I _
    rw [dist_eq_norm,show F 0 - c = (‖F 0‖-1) • c by rw [sub_smul,e,one_smul],
      norm_smul,hc,mul_one,Real.norm_eq_abs]
  have i := (norm_int h hp (F 0)).const_mul (8:ℝ)
  have j := (err_integrable h hp).const_mul (2:ℝ)
  have h₁ := integral_mono (norm_int h hp c) (i.add j) (fun x => unit_adjust _ _ _ he)
  rw [integral_add' i j,integral_const_mul,integral_const_mul] at h₁
  exact ⟨c,hc,by linarith [h₀ F hp hf]⟩

end Orient.Rigid
