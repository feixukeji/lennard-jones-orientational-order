import Orient.Thin.GasProfile

/-! The convergent connected expansion of the logarithm. -/
noncomputable section
open MeasureTheory Finset Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin.Cluster
variable {w : Window} {p : Period} {η β μ : ℝ} {k : ℕ} {x : Args k}

lemma root_integral_bound (hs : Suitable w η) (hp : 4 < p.L) (hb : 1 ≤ β)
    (hm : μ ≤ w.hi) (hx : x ∈ sectorSet η p k) (A : Finset (Fin k)) (n : ℕ) :
    |rootInt p (density w β μ η p x A) n| ≤
      (Real.exp (-2*β)*cost)^(n+1) * ((n:ℝ)+1)^(n+1) * (volume p.domain).toReal := by
  let W := density w β μ η p x A
  let a : Fin (n+1) := 0
  let c := Real.exp (-2*β)^(n+1)
  let F := fun y : Fin (n+1) → Plane => fullRoot W y a
  let R := fun y : Fin (n+1) → Plane => forestSum (kernel6 p y) {a} (univ.erase a)
  have hF : Measurable F := ((profile hs hp hb hm hx A).root_nice a).meas
  have hdom : ∀ᵐ y ∂productLaw p (Fin (n+1)),
      ENNReal.ofReal ‖F y‖ ≤ ENNReal.ofReal c * ENNReal.ofReal (R y) := by
    filter_upwards [product_ae p (n+1)] with y hy
    have h := ursell_bound hs hp hb hm hx A hy.1 hy.2 (mem_univ a)
    rw [card_univ,Fintype.card_fin] at h
    rw [← ENNReal.ofReal_mul (by unfold c; positivity),Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal h
  let D := ((n:ℝ)+1)^(n+1) * cost^(n+1)
  have hD : (∫⁻ y, ENNReal.ofReal (R y) ∂productLaw p (Fin (n+1))) ≤
      ENNReal.ofReal D * volume p.domain := by
    simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using forest_integral hp a
  have h := lintegral_mono_ae hdom
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have h1 := h.trans (mul_le_mul_right hD (ENNReal.ofReal c))
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top p.bounded_domain.measure_lt_top.ne)) h1
  have hc := cost_pos
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by unfold c; positivity : 0 ≤ c),
    ENNReal.toReal_ofReal (by unfold D; positivity : 0 ≤ D)] at h2
  change |∫ y, F y ∂productLaw p (Fin (n+1))| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm F).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    hF.norm.aestronglyMeasurable]
  refine h2.trans (le_of_eq ?_)
  unfold c D
  rw [mul_pow]
  ring

def ratio (β : ℝ) := 4 * Real.exp 1 * (Real.exp (-2*β)*cost)

lemma ratio_small : ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β, β₀ ≤ β → ratio β < 1 := by
  have h1 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (by norm_num : (-2 : ℝ) < 0))
  have h : Tendsto ratio atTop (𝓝 0) := by
    unfold ratio
    simpa only [Function.comp_apply,id_eq,mul_zero,zero_mul] using
      (h1.mul_const cost).const_mul (4*Real.exp 1)
  obtain ⟨t,ht⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds zero_lt_one))
  exact ⟨max t 1,le_max_right _ _,fun _ he => ht _ ((le_max_left _ _).trans he)⟩

lemma tree_factorial (n : ℕ) :
    ((n:ℝ)+1)^(n+1) * 2^n / n.factorial ≤ (4*Real.exp 1)^(n+1) := by
  have h1 := Real.pow_div_factorial_le_exp ((n+1 : ℕ) : ℝ) (by positivity) (n+1)
  have he : Real.exp ((n+1 : ℕ) : ℝ) = Real.exp 1 ^ (n+1) := by
    rw [← Real.exp_nat_mul,mul_one]
  rw [he,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h1
  have h2 : (n:ℝ)+1 ≤ 2^(n+1) := by exact_mod_cast (Nat.lt_two_pow_self (n := n+1)).le
  have h3 : (2:ℝ)^n ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 := mul_le_mul (mul_le_mul h2 h3 (by positivity) (by positivity)) h1
    (by positivity) (by positivity)
  rw [← mul_pow,← mul_pow,show (2:ℝ)*2 = 4 by norm_num] at h4
  refine le_trans (le_of_eq ?_) h4
  field_simp

lemma root_summable (hs : Suitable w η) (hp : 4 < p.L) (hb : 1 ≤ β)
    (hr : ratio β < 1) (hm : μ ≤ w.hi) (hx : x ∈ sectorSet η p k) (A : Finset (Fin k)) :
    SeriesBound (rootInt p (density w β μ η p x A)) := by
  have hc := cost_pos
  have hr' : 0 ≤ ratio β := by unfold ratio; positivity
  have hg := summable_geometric_of_lt_one hr' hr
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (((summable_nat_add_iff 1).mpr hg).mul_right (volume p.domain).toReal)
  intro n
  have h := root_integral_bound hs hp hb hm hx A n
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (2:ℝ)^n)) (by positivity)).trans ?_
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (tree_factorial n)
    (by positivity : 0 ≤ (Real.exp (-2*β)*cost)^(n+1))) (volume p.domain).toReal_nonneg
  unfold ratio
  rw [mul_pow (4 * Real.exp 1)]
  exact le_trans (le_of_eq (by ring)) h1

def contribution (w : Window) (β μ η : ℝ) (p : Period) (n : ℕ)
    (x : Args k) (A : Finset (Fin k)) :=
  rootInt p (density w β μ η p x A) n / (n+1).factorial

theorem expansion (hs : Suitable w η) (hp : 4 < p.L) (hb : 1 ≤ β)
    (hr : ratio β < 1) (hm : μ ≤ w.hi) (hx : x ∈ sectorSet η p k)
    (σ : Fin k → Bits) (A : Finset (Fin k)) :
    HasSum (fun n => contribution w β μ η p n x A)
      (sector (some p) (canonical w β μ η) σ x A) := by
  have h := profile hs hp hb hm hx A
  have h1 := root_summable hs hp hb hr hm hx A
  have h2 := log_series (a := massInt p (density w β μ η p x A))
    (by simpa using h.bounded_series 0) (h.bounded_series 1) h1 h.mass_zero h.recurrence
  rw [sector,canonical,correction,sector_points,mass_series hs hp hb hm hx A,h2]
  have h3 := h1.primitive_summable one_mem
  simp only [one_pow,mul_one] at h3
  exact h3.hasSum

end Orient.Thin.Cluster
