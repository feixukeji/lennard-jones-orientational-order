import Orient.Rec.Entropy
import Orient.Design.Walls

/-! Scalar estimates for the three annular tests in §5.2. -/
noncomputable section
open LJ Set Real MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec

lemma bin_failure {α : Type} [PseudoMetricSpace α] {r lam γ u C E : ℝ}
    (hr : 0 < r) (hl : 0 < lam) (hg : γ = lam/300) (hu : r/65 ≤ u)
    (f : α → ℝ) (hf : ∀ x y, f x ≤ f y + dist x y)
    {x y : α} (same : dist x y ≤ 2*γ/u) (fail : lam/r < f x)
    (rigid : r^2*f y^2 ≤ C*E) : lam^2/4 ≤ C*E := by
  have hp : 0 < u := by linarith
  have e : 2*γ/u ≤ lam/(2*r) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu hl.le]
  rw [div_lt_iff₀ hr] at fail
  have h := mul_le_mul_of_nonneg_right ((hf x y).trans
    (add_le_add_right (same.trans e) (f y))) hr.le
  rw [add_mul,show lam/(2*r)*r = lam/2 by field_simp] at h
  have t : lam/2 ≤ r*f y := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity) t 2]

lemma signed_average {α : Type} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]
    {f : α → ℝ} {a : ℝ} (hi : Integrable f Q)
    (h : ∀ᵐ x ∂Q, a ≤ f x) : a ≤ ∫ x, f x ∂Q := by
  simpa using integral_mono_ae (integrable_const a) hi h

lemma signed_component {v : Plane} {t : ℝ} (h : t < ‖v‖) (ht : 0 < t) :
    ∃ i : Fin 2, ∃ s : Bool, t/2 < if s then v i else -v i := by
  by_contra! e
  have a := e 0 true
  have b := e 0 false
  have c := e 1 true
  have d := e 1 false
  simp only [Bool.false_eq_true,↓reduceIte] at a b c d
  have x : |v 0| ≤ t/2 := abs_le.mpr ⟨by linarith,a⟩
  have y : |v 1| ≤ t/2 := abs_le.mpr ⟨by linarith,c⟩
  nlinarith [Local.norm_sq_coord v,pow_le_pow_left₀ (abs_nonneg _) x 2,
    pow_le_pow_left₀ (abs_nonneg _) y 2,sq_abs (v 0),sq_abs (v 1)]

lemma address_growth {x : ℝ} (hx : 1 ≤ x) :
    1+log x ≤ 8*x^(1/8:ℝ) := by
  have h := log_le_sub_one_of_pos (show 0 < x^(1/8:ℝ) from
    Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)
  rw [log_rpow (zero_lt_one.trans_le hx)] at h
  linarith

lemma square_failure {x lam v C E : ℝ} (hx : 1 ≤ x) (hl : 0 < lam)
    (signed : lam*x^(1/8:ℝ)/2 ≤ v)
    (avg : v^2 ≤ C*(1+log x)*E) : lam^2*(1+log x)/256 ≤ C*E := by
  have hx' := zero_lt_one.trans_le hx
  have h := mul_le_mul_of_nonneg_left (address_growth hx) hl.le
  have v' : lam*(1+log x)/16 ≤ v := by linarith
  have hp : 0 < 1+log x := by linarith [log_nonneg hx]
  apply le_of_mul_le_mul_right _ hp
  linarith [pow_le_pow_left₀ (by positivity) v' 2]

lemma wall_failure {z r : ℝ} (hr : 8 ≤ r) (hz : 1-2/r ≤ z) (lt : z < 1) :
    exp (-12)*(r/2)^8 ≤ (wall z).toReal := by
  have hp : 0 < r := by linarith
  have lo : 3/4 ≤ z := by linarith [(div_le_iff₀ hp).mpr (by linarith : (2:ℝ) ≤ 1/4*r)]
  have g : 0 < z-1/2 := by linarith
  have t : 0 < 1-z := by linarith
  rw [wall,ite_eq_right (by linarith : ¬ z ≤ 1/2),ite_eq_left lt,ENNReal.toReal_ofReal (by positivity),
    div_eq_mul_inv _ ((1-z)^8),← inv_pow]
  refine mul_le_mul (exp_le_exp.mpr ((le_div_iff₀ g).mpr (by linarith))) ?_
    (by positivity) (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [← one_div,div_le_div_iff₀ (by norm_num) t]
  linarith [(le_div_iff₀ hp).mp (by linarith : 1-z ≤ 2/r)]

lemma reserved_bit {r : Run} {j : ℕ} {p : Period} {X : Cloud} {a : Plane × Bits}
    (hx : r.admissible j p X) (ha : a ∈ X) {k : ℕ} (hk : k ≤ r.a.topBit j)
    (hg : r.gate p X a.1 k = 1) (hb : k ∉ a.2)
    {R : ℝ} (hr : 8 ≤ R) {z : ℝ} (hz : z ∈ r.args p X a.1 k) (fail : 1-2/R ≤ z) :
    exp (-12)*(R/2)^8 ≤ -log (r.bit p X a k) := by
  have lt := Concrete.strict ha hk hg hb hx.2.2.1
  rw [Concrete.surely hg hb,Run.survival,wall_log _ lt,log_exp,neg_neg]
  refine (wall_failure hr fail (lt z hz)).trans ?_
  let f := fun w => (wall w).toReal
  have nn (l : List ℝ) : 0 ≤ (l.map f).sum := List.sum_nonneg (by
    intro x h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact ENNReal.toReal_nonneg)
  suffices aux : ∀ l : List ℝ, z ∈ l → f z ≤ (l.map f).sum from aux _ hz
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro h
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_add_of_nonneg_right (nn _)
    exact le_add_of_nonneg_of_le ENNReal.toReal_nonneg (ih h)

end Orient.Rec
