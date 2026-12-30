import Order.VolumeProductDefs
import Order.VolumeSourceGeometry

/-! Near a marked point the depth controls the ratio of the two weights.
Far from it, the exponent error is paid by the sixth-power convolution
and the signed leading difference by the jump gap and the constant tail. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Product

variable {r : Run} {j : ℕ} {d : Disc} {u v : Plane} {B J s : ℝ}

private lemma weights {a : Params} (hu : u ∈ common a j d)
    (hv : v ∈ Metric.closedBall d.z d.R) (near : ‖v-u‖ ≤ nearRadius a j) :
    weight d u ≤ 6 * weight d v := by
  have m : ‖u-d.z‖ ≤ d.R - 2*nearRadius a j := by
    simpa only [common, Metric.mem_closedBall, dist_eq_norm] using hu
  have e : ‖v-d.z‖ ≤ d.R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hv
  have tri := norm_sub_le_norm_sub_add_norm_sub u v d.z
  rw [norm_sub_rev u v] at tri
  have base (L : ℝ) (le : d.R ≤ L) :
      1/(1+L-‖u-d.z‖)^4 ≤ 6 * (1/(1+L-‖v-d.z‖)^4) := by
    have pu : 0 < 1+L-‖u-d.z‖ := by linarith [norm_nonneg (v-u)]
    have pv : 0 < 1+L-‖v-d.z‖ := by linarith
    have h : 1+L-‖v-d.z‖ ≤ 3/2 * (1+L-‖u-d.z‖) := by linarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine (pow_le_pow_left₀ pv.le h 4).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [weight, weight, mul_add]
  exact add_le_add (base _ le_rfl) (base _ d.nested)

private lemma coefficients {P V R : ℝ} (pn : 1 ≤ P) (vn : 1 ≤ V) (rn : 1 ≤ R)
    (bn : 0 ≤ B) :
    (P*V*R^2)^2 * (1+B) ≤ P^6 * (V^2*R^8*(1+B)) := by
  rw [mul_pow, mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc]
  gcongr <;> norm_num

theorem costs (rn : 1 ≤ (r.a.R j:ℝ)) (vn : 1 ≤ r.B₀ j) (bn : 0 ≤ B) (hs : |s| = 1)
    (jn : 0 ≤ J) (hu : u ∈ common r.a j d) (hv : v ∈ Metric.closedBall d.z d.R) :
    let P := Flow.factor r.a
    let V := r.B₀ j
    let R := (r.a.R j:ℝ)
    let D := P*V*R^2*(1+B)*weight d u
    let L := P^6 * (J + V^2 * R^8 * (1+B) * cost r.a j d u v)
    0 ≤ L ∧
    (‖v-u‖ ≤ nearRadius r.a j → D ≤ 6*L) ∧
    ∀ h g : ℝ, |g| ≤ P*V → |h-g| ≤ P*V*(1+B)*weight d v →
      (nearRadius r.a j < ‖v-u‖ →
        |g| ≤ P*V*R^2 / (1+‖v-u‖)^6 ∧ s*(h-g) ≤ J + P*V*R^2 / (1+d.R)^6) →
      s*(h-g) ≤ L ∧ D * |g| ≤ 6*L := by
  intro P V R D L
  change 1 ≤ V at vn
  change 1 ≤ R at rn
  have pn : 1 ≤ P := Flow.factor_one _
  let A := P*V*R^2
  let T := A^2*(1+B)
  have a1 : 1 ≤ A :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le pn vn) (one_le_pow₀ rn)
  have pv : P*V ≤ A := le_mul_of_one_le_right (by positivity) (one_le_pow₀ rn)
  have at' : A ≤ T := (le_self_pow₀ a1 (by decide : 2 ≠ 0)).trans
    (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right bn))
  have tn : 0 ≤ T := zero_le_one.trans (a1.trans at')
  have wu := Source.weight_nn d u
  have wv := Source.weight_nn d v
  have dn : 0 ≤ D := by unfold D; positivity
  let C := cost r.a j d u v
  let near := if ‖v-u‖ ≤ nearRadius r.a j then weight d v else 0
  let conv := weight d u / (1+‖v-u‖)^6
  let tail := 1/(1+d.R)^6
  have mn : 0 ≤ near := by unfold near; split <;> positivity
  have cn : 0 ≤ conv := by unfold conv; positivity
  have fn : 0 ≤ tail := by unfold tail; positivity
  have total : C = near + conv + tail := rfl
  have pay (y : ℝ) (ny : 0 ≤ y) (le : y ≤ C) : J + T*y ≤ L := by
    unfold L
    rw [mul_add, ← mul_assoc (P^6)]
    exact add_le_add (le_mul_of_one_le_left jn (one_le_pow₀ pn))
      (mul_le_mul (coefficients pn vn rn bn) le ny (by positivity))
  have paid (y : ℝ) (ny : 0 ≤ y) (le : y ≤ C) : T*y ≤ L :=
    (le_add_of_nonneg_left jn).trans (pay y ny le)
  have ln : 0 ≤ L := by
    have le := paid 0 le_rfl (by rw [total]; positivity)
    rwa [mul_zero] at le
  have local_le (small : ‖v-u‖ ≤ nearRadius r.a j) : T * weight d v ≤ L := by
    apply paid _ wv
    rw [total, show near = weight d v from ite_eq_left small]
    exact (le_add_of_nonneg_right cn).trans (le_add_of_nonneg_right fn)
  have local_error (small : ‖v-u‖ ≤ nearRadius r.a j) : D*A ≤ 6*L := by
    calc
      _ = T * weight d u := by unfold T D A; ring
      _ ≤ T * (6*weight d v) := mul_le_mul_of_nonneg_left (weights hu hv small) tn
      _ = 6*(T * weight d v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (local_le small) (by norm_num)
  refine ⟨ln, fun small => (le_mul_of_one_le_right dn a1).trans (local_error small), ?_⟩
  intro h g size diff far
  rcases le_or_gt ‖v-u‖ (nearRadius r.a j) with small | large
  · have coeff : P*V*(1+B) ≤ T :=
      mul_le_mul_of_nonneg_right (pv.trans (le_self_pow₀ a1 (by decide : 2 ≠ 0))) (by positivity)
    exact ⟨(Flow.sign_le hs).trans (diff.trans
      ((mul_le_mul_of_nonneg_right coeff wv).trans (local_le small))),
      (mul_le_mul_of_nonneg_left (size.trans pv) dn).trans (local_error small)⟩
  obtain ⟨bound, lead⟩ := far large
  constructor
  · have le : tail ≤ C := by rw [total]; exact le_add_of_nonneg_left (add_nonneg mn cn)
    refine lead.trans (le_trans ?_ (pay tail fn le))
    rw [show T * tail = T / (1+d.R)^6 by unfold tail; rw [mul_one_div]]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right at' (by positivity))
  calc
    _ ≤ D * (A/(1+‖v-u‖)^6) := mul_le_mul_of_nonneg_left bound dn
    _ = T * conv := by unfold D T conv A; ring
    _ ≤ L := paid conv cn (by
      rw [total]
      exact (le_add_of_nonneg_left mn).trans (le_add_of_nonneg_right fn))
    _ ≤ 6*L := le_mul_of_one_le_left ln (by norm_num)

end Orient.Evo.Volume.Product
