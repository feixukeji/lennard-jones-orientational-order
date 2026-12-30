import Order.VolumeSourceCentre

/-! Separate the constant jump gap from the error integrated against
the spatial cost. Only the jump coefficient depends on the disc. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume.Source
open Concrete Thin

def charge (a : Params) (P : ℝ) := P * (Flow.factor a)^6

def jump (r : Run) (j : ℕ) (D : Disc) (P : ℝ) :=
  charge r.a P * r.a.δ j * volume.real (common r.a j D)

def budget (a : Params) (P Q : ℝ) := charge a P * insideCost a + 2 * outsideCost a Q

theorem paid (w : Window) (P Q : ℝ) : ∀ᶠ a in table w, budget a P Q ≤ a.C := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  let a := sample w q η L Ct ct 0 0 0
  filter_upwards [knobs_large (by decide : 23 < 26) (budget a P Q)] with h hc
  exact .of_forall fun _ _ _ => hc.le

variable {r : Run} {j : ℕ} {D : Disc} {x : Plane} {B P Q sign J : ℝ}

lemma jump_nn (pn : 1 ≤ P) (dn : 0 ≤ r.a.δ j) (D : Disc) : 0 ≤ jump r j D P :=
  mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans pn)
    (pow_nonneg (zero_le_one.trans (Flow.factor_one _)) _)) dn) measureReal_nonneg

lemma interior_bound (pn : 1 ≤ P) (dn : 0 ≤ r.a.δ j) (rn : 1 ≤ (r.a.R j:ℝ))
    (bn : 0 ≤ B) (hx : x ∈ Metric.closedBall D.z D.R)
    {g h : Plane → ℝ} (ig : IntegrableOn g (common r.a j D)) (ih : IntegrableOn h (common r.a j D))
    (bound : ∀ u ∈ common r.a j D, sign * (g u - h u) ≤
      P * (Flow.factor r.a)^6 * r.a.δ j * (J + multiplier r j B * cost r.a j D u x)) :
    sign * ((∫ u in common r.a j D, g u) - ∫ u in common r.a j D, h u) ≤
      jump r j D P * J + charge r.a P * insideCost r.a * allowance r j D x B := by
  let A := common r.a j D
  let T := charge r.a P * r.a.δ j
  let M := multiplier r j B
  have tn : 0 ≤ T := by
    have := Flow.factor_one r.a
    unfold T charge
    positivity
  have mn : 0 ≤ M := by unfold M multiplier; positivity
  obtain ⟨H, hi, major, price⟩ := cost_bound r.a j rn hx
  have ci : IntegrableOn (fun _ => J) A := integrableOn_const (common_fin r.a j D)
  have lhs : IntegrableOn (fun u => sign * (g u - h u)) A := (ig.sub ih).const_mul _
  have rhs : IntegrableOn (fun u => T * (J + M * H u)) A :=
    (ci.add (hi.const_mul M)).const_mul T
  have le := setIntegral_mono_on lhs rhs (common_meas ..) (fun u hu =>
    (bound u hu).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (major u hu) mn)) tn))
  rw [integral_const_mul, integral_sub ig ih, integral_const_mul, integral_add ci (hi.const_mul M),
    setIntegral_const, smul_eq_mul, integral_const_mul] at le
  exact (le.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left price mn)) tn)).trans_eq
    (by unfold jump allowance A T M; ring)

lemma combine (rn : 1 ≤ (r.a.R j:ℝ)) (dn : 0 ≤ r.a.δ j) (bn : 0 ≤ B)
    (pay : budget r.a P Q ≤ r.a.C) {g h e f : ℝ}
    (inner : sign * (g-h) ≤ jump r j D P * J + charge r.a P * insideCost r.a * allowance r j D x B)
    (left : sign * e ≤ outsideCost r.a Q * allowance r j D x B)
    (right : -sign * f ≤ outsideCost r.a Q * allowance r j D x B) :
    sign * ((g+e)/(r.a.R j:ℝ)^2 - (h+f)/(r.a.R j:ℝ)^2) ≤
      jump r j D P / (r.a.R j:ℝ)^2 * J + slope r j * (1+B) * weight D x := by
  have pos := pow_pos (zero_lt_one.trans_le rn) 2
  rw [← sub_div, ← mul_div_assoc, div_le_iff₀ pos, add_mul, mul_right_comm _ J,
    div_mul_cancel₀ _ pos.ne']
  calc
    _ = sign * (g-h) + (sign*e + -sign*f) := by ring
    _ ≤ _ := add_le_add inner (add_le_add left right)
    _ = jump r j D P * J + budget r.a P Q * allowance r j D x B := by
      unfold budget
      ring
    _ ≤ jump r j D P * J + r.a.C * allowance r j D x B :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right pay (allowance_nn dn bn _ _))
    _ = _ := by unfold allowance multiplier slope; ring

end Orient.Evo.Volume.Source
