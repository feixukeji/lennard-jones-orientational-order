import Order.PairSlots

/-! The same pair estimate with or without a first-order term.
At a shallow root the two endpoints of the comparison suffice. -/
noncomputable section
open LJ Real Filter
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

lemma pair_units {q v : Plane} {D : ℝ} :
    D*‖q‖ ≤ √((D*‖q‖)^2+‖v‖^2) ∧ ‖v‖ ≤ √((D*‖q‖)^2+‖v‖^2) :=
  ⟨le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
    le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩

theorem pair_compare (w : Window) {d : ℝ} (hd : 0 < d) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ R ≥ (1:ℝ), ∀ z u q v : Plane,
      d*R ≤ ‖z‖ → d*R ≤ ‖z+u‖ → ∀ deep : Prop,
      let b := if deep then ‖u‖/R else 1
      let Q := (b*‖q‖)^2+‖v‖^2
      let D := if deep then fderiv ℝ (pairJoint a) (z,q) (u,v) else 0
      |pair a (z+u) (q+v) - pair a z q - D| ≤ K/ R^8 * Q ∧
      ∀ h : Plane, |fderiv ℝ (pair a (z+u)) (q+v) h - fderiv ℝ (pair a z) q h| ≤
        K/R^8 * √Q * ‖h‖ := by
  obtain ⟨A,ha,expand⟩ := pair_expansion w hd
  obtain ⟨B,hb,base⟩ := pair_base w hd
  let M := 1 + d⁻¹
  have one : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have mp := zero_lt_one.trans_le one
  let K := (4*A*M^2 + 5*B)/d^8
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [expand,base] with a compare fixed
  intro R hr z u q v start stop deep b Q D
  have rp := zero_lt_one.trans_le hr
  have low := le_mul_of_one_le_right hd.le hr
  have nQ : 0 ≤ Q := by unfold Q; positivity
  have eq : K/R^8 = 4*(A/(d*R)^8)*M^2+5*(B/(d*R)^8) := by
    unfold K
    rw [mul_pow d R]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  obtain ⟨left,right⟩ := pair_units (q := q) (v := v) (D := b)
  have right' : ‖v‖ ≤ √Q := right
  have square : (√Q)^2 = Q := sq_sqrt nQ
  by_cases live : deep
  · have unit : ‖u‖/(d*R)*‖q‖ ≤ M*√Q := by
      have change : ‖u‖/(d*R)*‖q‖ = d⁻¹*(b*‖q‖) := by
        simp only [b,ite_eq_left live,div_eq_mul_inv,mul_inv]
        ring
      rw [change]
      exact mul_le_mul (le_add_of_nonneg_left zero_le_one) left (by positivity) mp.le
    have size : ‖u‖/(d*R)*‖q‖ + ‖v‖ ≤ 2*M*√Q := by
      linarith only [unit,right',le_mul_of_one_le_left (sqrt_nonneg Q) one]
    obtain ⟨val,force⟩ := compare _ low z u q v start stop
    rw [show D = fderiv ℝ (pairJoint a) (z,q) (u,v) from ite_eq_left live,eq]
    constructor
    · have both : (‖u‖/(d*R)*‖q‖)^2 + ‖v‖^2 ≤ 4*M^2*Q := by
        have h := pow_le_pow_left₀ (by positivity) size 2
        rw [mul_pow,mul_pow,square] at h
        linarith only [h,show 0 ≤ ‖u‖/(d*R)*‖q‖*‖v‖ by positivity]
      exact val.trans ((mul_le_mul_of_nonneg_left both (by positivity)).trans
        (by linarith only [show 0 ≤ B/(d*R)^8*Q by positivity]))
    intro h
    have le : 2*M ≤ 4*M^2 := by nlinarith only [one]
    refine (force h).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have half := size.trans (mul_le_mul_of_nonneg_right le (sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_left half (by positivity)).trans
      (by linarith only [show 0 ≤ B/(d*R)^8*√Q by positivity])
  have first : ‖q‖ ≤ √Q := by
    rw [show b = 1 from ite_eq_right live,one_mul] at left
    simpa only [Q,b,ite_eq_right live,one_mul] using left
  have last : ‖q+v‖ ≤ 2*√Q := (norm_add_le q v).trans (by linarith only [first,right'])
  have scale {p : Plane} (h : d*R ≤ ‖p‖) : B/‖p‖^8 ≤ B/(d*R)^8 :=
    div_le_div_of_nonneg_left hb.le (by positivity) (pow_le_pow_left₀ (by positivity) h _)
  obtain ⟨_,x,y,_⟩ := fixed z (low.trans start)
  obtain ⟨_,x',y',_⟩ := fixed (z+u) (low.trans stop)
  rw [show D = 0 from ite_eq_right live,sub_zero,eq]
  constructor
  · refine (abs_sub _ _).trans ((add_le_add (x' _) (x _)).trans ?_)
    refine (add_le_add (mul_le_mul (scale stop) (pow_le_pow_left₀ (norm_nonneg _) last 2)
      (sq_nonneg _) (by positivity)) (mul_le_mul (scale start)
        (pow_le_pow_left₀ (norm_nonneg _) first 2) (sq_nonneg _) (by positivity))).trans ?_
    rw [mul_pow (2:ℝ),square]
    linarith only [show 0 ≤ A/(d*R)^8*M^2*Q by positivity]
  intro h
  refine (abs_sub _ _).trans ((add_le_add (y' _ h) (y _ h)).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (add_le_add (mul_le_mul (scale stop) last (norm_nonneg _) (by positivity))
    (mul_le_mul (scale start) first (norm_nonneg _) (by positivity))).trans ?_
  linarith only [show 0 ≤ A/(d*R)^8*M^2*√Q by positivity,
    show 0 ≤ B/(d*R)^8*√Q by positivity]

end Orient.Vib.Mod
