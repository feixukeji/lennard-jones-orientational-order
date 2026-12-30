import Orient.Swap.Str.Condition
import Orient.Swap.WallCost

/-! A two-event version of the entropy argument. Couple a large wall
argument to a small one. The midpoint stays a fixed distance from that
wall, so one obtains a tail bound in its energy, without differentiating
the singular wall or integrating out the other coordinates. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Orient.Couple
namespace Orient.Swap.Str.Gibbs

variable {d : ℕ} (G : Gibbs d) {A B : Set (Vec d)} {s : ℝ}

theorem events (mt : MidpointTransport) (ma : MeasurableSet A) (mb : MeasurableSet B)
    (gap : ∀ x ∈ G.support, x ∈ A → ∀ y ∈ G.support, y ∈ B →
      let m := interpolate (1/2) (x,y)
      m ∈ G.support ∧ G.K m ≤ (G.K x+G.K y)/2 - s) :
    G.P.real A * G.P.real B ≤ Real.exp (-2*s) := by
  by_cases ha : G.P A = 0
  · simp [measureReal_def,ha,(Real.exp_pos _).le]
  by_cases hb : G.P B = 0
  · simp [measureReal_def,hb,(Real.exp_pos _).le]
  have p := G.cond_entropy ma ha
  have q := G.cond_entropy mb hb
  obtain ⟨J,h,_,_,seg⟩ := mt _ _ _ _ _ p q 0 (by simp)
  obtain ⟨H,ent,le⟩ := seg (1/2) (by constructor <;> norm_num)
  have := p.1
  have := prob_of_coupled h
  have l := fst_mp h
  have r := snd_mp h
  let m := @interpolate d (1/2)
  have mm : Measurable m := by unfold m interpolate; fun_prop
  let f := fun z : Vec d × Vec d => (G.K z.1+G.K z.2)/2 - s
  have a := G.cond_ok ha
  have b := G.cond_ok hb
  have i := l.integrable_comp_of_integrable a.1
  have j := r.integrable_comp_of_integrable b.1
  have u : Integrable f J := ((i.add j).div_const _).sub (integrable_const _)
  have e : ∀ᵐ z ∂J, m z ∈ G.support ∧ G.K (m z) ≤ f z := by
    filter_upwards [l.quasiMeasurePreserving.ae a.2,l.quasiMeasurePreserving.ae (G.restricted ma),
      r.quasiMeasurePreserving.ae b.2,r.quasiMeasurePreserving.ae (G.restricted mb)]
      with z l₁ l₂ r₁ r₂
    exact gap _ l₁ l₂ _ r₁ r₂
  obtain ⟨b₀,lo⟩ := G.low
  have k : Integrable (G.K ∘ m) J := by
    refine ((integrable_const |b₀|).add u.abs).mono' (G.km.comp mm).aestronglyMeasurable ?_
    filter_upwards [e] with z hz
    change ‖G.K (m z)‖ ≤ |b₀| + |f z|
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [lo _ hz.1,neg_le_abs b₀,abs_nonneg (f z)],
      by linarith [hz.2,le_abs_self (f z),abs_nonneg b₀]⟩
  have t := variational ent ((ae_map_iff mm.aemeasurable G.sm).mpr (e.mono fun _ z => z.1))
    ((integrable_map_measure G.km.aestronglyMeasurable mm.aemeasurable).mpr k)
    G.den.nn G.norm G.eq
  rw [integral_map mm.aemeasurable G.km.aestronglyMeasurable] at t
  have c := integral_mono_ae k u (e.mono fun _ z => z.2)
  have t' : Integrable (fun z => ((G.K ∘ Prod.fst) z+(G.K ∘ Prod.snd) z)/2) J :=
    (i.add j).div_const _
  unfold f at c
  erw [integral_sub t' (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_div,integral_add i j,Fibre.pull l G.km,Fibre.pull r G.km] at c
  have a' : 0 < G.P.real A := ENNReal.toReal_pos ha (measure_ne_top _ _)
  have b' : 0 < G.P.real B := ENNReal.toReal_pos hb (measure_ne_top _ _)
  rw [← Real.log_le_iff_le_exp (mul_pos a' b'),Real.log_mul a'.ne' b'.ne']
  simp only [Function.comp_apply] at c
  linarith only [le,t,c]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SingleWall (L : Vec d → E) (α : ℝ) : Prop where
  meas : Measurable (fun x => ‖L x‖)
  interior : ∀ x ∈ G.support, ‖L x‖ < 1
  mid : ∀ x y, L (interpolate (1/2) (x,y)) = (1/2:ℝ) • L x + (1/2:ℝ) • L y
  convex : ∀ x ∈ G.support, ∀ y ∈ G.support, let m := interpolate (1/2) (x,y)
    let J := fun z => G.K z - ψ ‖L z‖
    m ∈ G.support ∧ J m ≤ (J x+J y)/2 - α*‖L x-L y‖^2

lemma wall_meas : Measurable ψ := by
  have eq : ψ = fun z => if z < 1 then expNegInvGlue ((z-1/2)/3)/(1-z)^8 else 0 := by
    funext z
    split
    · exact ψ_formula (by assumption)
    next e =>
      simp only [ψ,wall,ite_eq_right (by linarith : ¬ z ≤ 1/2),ite_eq_right e,ENNReal.toReal_top]
  rw [eq]
  have m := (show ContDiff ℝ 1 expNegInvGlue from expNegInvGlue.contDiff).continuous.measurable
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    ((m.comp (show Measurable (fun z : ℝ => (z-1/2)/3) by fun_prop)).div
      (show Measurable (fun z : ℝ => (1-z)^8) by fun_prop)) measurable_const

variable {L : Vec d → E} {α : ℝ}

theorem wall_tail (mt : MidpointTransport) (w : G.SingleWall L α)
    (nn : 0 ≤ α) (typical : (1:ℝ)/2 ≤ G.P.real {z | ‖L z‖ ≤ 1/8}) (u : ℝ) :
    G.P.real {z | 1/4 ≤ ‖L z‖ ∧ u ≤ ψ ‖L z‖} ≤
      2 * Real.exp (2*ψ (9/16) - α/32 - u) := by
  let A := {z | 1/4 ≤ ‖L z‖ ∧ u ≤ ψ ‖L z‖}
  let B := {z | ‖L z‖ ≤ 1/8}
  have ma : MeasurableSet A := (measurableSet_le measurable_const w.meas).inter
    (measurableSet_le measurable_const (wall_meas.comp w.meas))
  have mb : MeasurableSet B := measurableSet_le w.meas measurable_const
  have g := G.events mt ma mb (s := α/64+u/2-ψ (9/16)) (by
    intro x hx a y hy b m
    obtain ⟨sm,conv⟩ := w.convex x hx y hy
    have d : 1/8 ≤ ‖L x-L y‖ := by
      change ‖L y‖ ≤ 1/8 at b
      linarith [a.1,norm_sub_norm_le (L x) (L y)]
    have e : ‖L m‖ ≤ 9/16 := by
      unfold m
      rw [w.mid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      change ‖L y‖ ≤ 1/8 at b
      linarith [w.interior _ hx]
    have h := wall_mono (show ‖L m‖ ∈ Iio 1 by exact e.trans_lt (by norm_num))
      (show (9/16:ℝ) ∈ Iio 1 by norm_num) e
    have n : 0 ≤ ψ ‖L y‖ := ENNReal.toReal_nonneg
    have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) d 2) nn
    refine ⟨sm,?_⟩
    dsimp only [m] at *
    linarith only [conv,c,h,n,a.2])
  have n := mul_le_mul_of_nonneg_left typical (measureReal_nonneg (μ := G.P) (s := A))
  rw [show -2*(α/64+u/2-ψ (9/16)) = 2*ψ (9/16)-α/32-u by ring] at g
  change G.P.real A ≤ _
  linarith only [n,g]

end Orient.Swap.Str.Gibbs
