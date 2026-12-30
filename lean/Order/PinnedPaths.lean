import Order.ChartPairs

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned
open Concrete

variable {ι : Type} [Fintype ι] {N : ℕ} {Z X : ι → Patch}

private lemma path_step (h : Consistent N Z X) (v w : Lattice)
    (hv : hex v ≤ N) (hw : hex (v+w) ≤ N) (t : ℝ) :
    t * grad X (v+w) ≤ (t+1) * grad X v + t*(t+1) * grad X w := by
  have inc : (∑ i, ‖X i (v+w) - X i v‖^2) = grad X w := by
    have eq := h v (v+w) hv hw _ norm_covariant
    rw [add_sub_cancel_left] at eq
    exact eq
  have young (a b : Plane) : t * ‖a+b‖^2 ≤ (t+1)*‖a‖^2 + t*(t+1)*‖b‖^2 := by
    simp only [Low.norm_two, PiLp.add_apply]
    linarith only [sq_nonneg (a 0 - t*b 0), sq_nonneg (a 1 - t*b 1)]
  rw [← inc]
  unfold grad
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [show edge X (v+w) i = edge X v i + (X i (v+w) - X i v) by unfold edge; abel]
  exact young _ _

private lemma orbit_step (h : Consistent N Z X) (v w : Lattice)
    (hv : hex v ≤ N) (hw : hex (v+w) ≤ N) (t : ℝ) :
    t * orbit (grad X) (v+w) ≤
      (t+1) * orbit (grad X) v + t*(t+1) * orbit (grad X) w := by
  have a := path_step h v w hv hw t
  have b := path_step h (R v) (R w) (by rwa [hex_R]) (by rwa [← R_add, hex_R]) t
  have c := path_step h (R (R v)) (R (R w)) (by rwa [hex_R, hex_R])
    (by rwa [← R_add, hex_R, ← R_add, hex_R]) t
  simp only [orbit, R_add]
  linarith only [a, b, c]

theorem Consistent.path (h : Consistent N Z X) (m j : ℕ) (hm : m ≤ N) (hj : j < m) :
    orbit (grad X) (side m j) ≤ (m:ℝ)^2 * nearest X := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    by_cases zero : m = 0
    · subst m
      have : j = 0 := by omega
      subst j
      norm_num [show side 1 0 = e by decide, nearest]
    have pos : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero zero
    have rot : orbit (grad X) (R e) = nearest X := by
      have he : hex e ≤ N := by rw [show hex e = 1 by decide]; omega
      unfold nearest orbit
      rw [R_three, h.grad_neg he]
      ring
    obtain ⟨i, w, hi, unit, step⟩ : ∃ i w, i < m ∧ orbit (grad X) w = nearest X ∧
        side (m+1) j = side m i + w := by
      cases j with
      | zero => exact ⟨0, e, by omega, rfl, by ext <;> simp [side, e]⟩
      | succ j => exact ⟨j, R e, by omega, rot, by ext <;> simp [side, e, R]⟩
    have prev : m ≤ N := by omega
    have bound := orbit_step h (side m i) w ((hex_side hi.le).trans_le prev)
      (by rw [← step, hex_side hj.le]; exact hm) m
    rw [unit] at bound
    rw [step, Nat.cast_succ]
    apply le_of_mul_le_mul_left _ pos
    linarith only [bound, mul_le_mul_of_nonneg_left (ih i prev hi)
      (by positivity : 0 ≤ (m:ℝ)+1)]

theorem Consistent.kernel (h : Consistent N Z X) {s : ℝ}
    (hs : 1 ≤ s) (size : 2*⌈2*s⌉₊ ≤ N) :
    (∑ v ∈ offsets s, grad X v / ‖pt v‖^8)/2 ≤ 2*nearest X := by
  let F (v : Lattice) := grad X v / ‖pt v‖^8
  -- Only the truncated kernel is known to be even.
  have even (v) : cut s F (-v) = cut s F v := by
    simp only [cut, pt_neg, norm_neg]
    split
    next inside =>
      have hv : hex v ≤ N := by
        refine le_trans ?_ size
        exact_mod_cast (show (hex v:ℝ) ≤ 2*⌈2*s⌉₊ by
          linarith only [route_length v, Nat.le_ceil (2*s), hs, inside])
      simp only [F, h.grad_neg hv, pt_neg, norm_neg]
    rfl
  have bound (v) : orbit (cut s F) v ≤ orbit (grad X) v / ‖pt v‖^8 := by
    rw [orbit_cut]
    split
    · simp only [F, orbit, norm_R, add_div]
      exact le_rfl
    exact div_nonneg (orbit_nn X _) (by positivity)
  let T := 2*⌈2*s⌉₊ + 1
  have big : 3 ≤ T := by
    have one : 1 ≤ ⌈2*s⌉₊ := by
      exact_mod_cast (show (1:ℝ) ≤ ⌈2*s⌉₊ by linarith [Nat.le_ceil (2*s)])
    unfold T
    omega
  let K := shell (cut s F)
  have tail : ∑ i ∈ Ico 2 T, K i ≤ (49/50) * nearest X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (tax_bound big) (orbit_nn X e))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨lo, up⟩ := mem_Ico.mp hi
    have hiN : i ≤ N := (Nat.le_of_lt_succ up).trans size
    have coeff := coeff_ge (far_side lo j)
    refine (bound (side i j)).trans ?_
    rw [div_eq_inv_mul, ← one_div, tax, mul_assoc]
    exact mul_le_mul coeff (h.path i j hiN (mem_range.mp hj))
      (orbit_nn X _) (le_trans (by positivity) coeff)
  have first : K 1 ≤ nearest X := by
    rw [show K 1 = orbit (cut s F) e by
      simp only [K, shell, sum_range_one, show side 1 0 = e by decide]]
    simpa [nearest] using bound e
  have zero : K 0 = 0 := by simp [K, shell]
  rw [sum_Ico_eq_sub _ (by omega : 2 ≤ T), sum_range_succ _ 1, sum_range_one, zero] at tail
  have agree : ∑ v ∈ offsets s, F v = ∑ v ∈ offsets s, cut s F v :=
    sum_congr rfl fun v hv => (ite_eq_left ((offsets_iff v s).mp hv).2).symm
  have idem : cut s (cut s F) = cut s F := by
    funext v
    by_cases hv : ‖pt v‖ ≤ s <;> simp [cut, hv]
  change (∑ v ∈ offsets s, F v)/2 ≤ _
  rw [agree, sum_offsets s (cut s F) even, idem]
  change 2 * (∑ i ∈ range T, K i) / 2 ≤ _
  linarith only [tail, first, show 0 ≤ nearest X from orbit_nn X e]

end Orient.Vib.Pinned
