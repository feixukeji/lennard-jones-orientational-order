import Orient.Rigid.Orientation

/-! Determine a single motion from a large equilateral triangle and bound the
error at each remaining point by its three distances to the vertices. -/
open LJ LJ.Local Metric
noncomputable section
namespace Orient.Rigid

variable {f : Plane → Plane} {e u : ℝ} {z x y : Plane}

private lemma distances (he : 0 ≤ e) (hs : e ≤ 1/10^10) (hu : 10 ≤ u)
    (ha : Almost f e (closedBall z u)) (hx : x ∈ closedBall z u) (hy : y ∈ closedBall z u) :
    |dist (f x) (f y) - dist x y| ≤ 10^6*e*u ∧ dist (f x) (f y) ≤ 3*u ∧
    |dist (f x) (f y)^2 - dist x y^2| ≤ 10^6*e*u^2 := by
  have h := ha x hx y hy
  have h₁ : dist x y ≤ 2*u := by
    linarith [dist_triangle_right x y z, mem_closedBall.mp hx, mem_closedBall.mp hy]
  have h₂ : |dist (f x) (f y) - dist x y| ≤ 30000*e*u := by
    linarith [mul_le_mul_of_nonneg_left (show dist x y + 1 ≤ 3*u by linarith) he]
  have h₃ : dist (f x) (f y) ≤ 3*u := by
    linarith [(abs_le.mp h₂).2, mul_le_mul_of_nonneg_right hs (show 0 ≤ u by linarith)]
  refine ⟨by linarith [abs_nonneg (dist (f x) (f y) - dist x y)], h₃, ?_⟩
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  have h₄ : dist (f x) (f y) + dist x y ≤ 5*u := by linarith
  have h₅ := mul_le_mul h₄ h₂ (abs_nonneg _) (by linarith)
  linarith [mul_nonneg he (sq_nonneg u)]

private lemma project (he : 0 ≤ e) (hs : e ≤ 1/10^10) (hu : 10 ≤ u)
    (ha : Almost f e (closedBall z u)) (hx : x ∈ closedBall z u) (hy : y ∈ closedBall z u)
    {a : ℝ} (h : dist (f y - f z) (rotP a (y-z)) ≤ 3*(10^6*e)*u) :
    |inner ℝ ((rotP a).symm (f x - f z) - (x-z)) (y-z)| ≤ 12*(10^6*e)*u^2 := by
  have hz : z ∈ closedBall z u := mem_closedBall_self (by linarith)
  obtain ⟨-, h₁, h₂⟩ := distances he hs hu ha hx hz
  have h₃ := (distances he hs hu ha hy hz).2.2
  have h₄ := (distances he hs hu ha hx hy).2.2
  rw [dist_eq_norm] at h₁
  rw [dist_eq_norm, dist_eq_norm] at h₂ h₃
  rw [dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right (f x) (f y) (f z),
    ← sub_sub_sub_cancel_right x y z, norm_sub_sq_real, norm_sub_sq_real (x-z) (y-z)] at h₄
  rw [dist_eq_norm] at h
  have h₅ := (abs_real_inner_le_norm (f x - f z) (f y - f z - rotP a (y-z))).trans
    (mul_le_mul h₁ h (norm_nonneg _) (by linarith))
  rw [inner_sub_right] at h₅
  rw [inner_sub_left, ← (rotP a).inner_map_map ((rotP a).symm (f x - f z)),
    LinearIsometryEquiv.apply_symm_apply]
  rw [abs_le] at h₂ h₃ h₄ h₅ ⊢
  constructor <;> linarith [mul_nonneg he (sq_nonneg u)]

private lemma two_axes {v : Plane} {b : ℝ} (hu : 0 < u)
    (h₁ : |inner ℝ v (u • E)| ≤ b*u^2)
    (h₂ : |inner ℝ v (u • rot6 E)| ≤ b*u^2) :
    ‖v‖ ≤ 4*b*u := by
  have h (w : Plane) (hw : |inner ℝ v (u • w)| ≤ b*u^2) :
      |inner ℝ v w| ≤ b*u := by
    rw [real_inner_smul_right, abs_mul, abs_of_pos hu] at hw
    exact le_of_mul_le_mul_left (by linarith : u * |inner ℝ v w| ≤ u * (b*u)) hu
  have a := h _ h₁
  have c := h _ h₂
  simp [inner_coord, E, rot6_apply0, rot6_apply1] at a c
  have d : |v 1| ≤ 3*b*u := by
    have e' : |v 1 * Real.sqrt 3| ≤ 3*b*u := by
      rw [abs_le] at a c ⊢
      constructor <;> linarith
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at e'
    have s : 1 ≤ Real.sqrt 3 := by norm_num
    exact (le_mul_of_one_le_right (abs_nonneg _) s).trans e'
  have hl : ‖v‖ ≤ |v 0| + |v 1| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sq_coord, add_sq, sq_abs, sq_abs]
    linarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
  linarith

set_option maxHeartbeats 500000 in
theorem motion (he : 0 ≤ e) (hs : e ≤ 1/10^10) (hu : 10 ≤ u)
    (ha : Almost f e (closedBall z u)) (hf : Looks f e (closedBall z u)) :
    ∃ a, ∀ x ∈ closedBall z u, ‖f x - (f z + rotP a (x-z))‖ ≤ 48*(10^6*e)*u := by
  have hz : z ∈ closedBall z u := mem_closedBall_self (by linarith)
  have hu' : 0 < u := by linarith
  let p := z + u • E
  let r := z + u • rot6 E
  have d : dist E (rot6 E) = 1 := by
    rw [dist_comm, dist_eq_norm, ← rot6_rot6]
    simp
  have dp : dist p z = u := by simp [p, dist_eq_norm, norm_smul, Real.norm_of_nonneg hu'.le]
  have dr : dist r z = u := by simp [r, dist_eq_norm, norm_smul, Real.norm_of_nonneg hu'.le]
  have dpr : dist r p = u := by
    unfold r p
    rw [dist_comm, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hu'.le, ← dist_eq_norm, d, mul_one]
  have hp : p ∈ closedBall z u := mem_closedBall.mpr dp.le
  have hr : r ∈ closedBall z u := mem_closedBall.mpr dr.le
  have cc : 0 < Local.cross E (rot6 E) := by
    simp [Local.cross,E,rot6_apply1]
  have sign := orientation (convex_closedBall _ _) hf ha hs (R := u) (by linarith) hz
    (v := E) (w := rot6 E) (by norm_num) (by norm_num) (by rw [d]; norm_num) cc hp hr
  have sqd {x y} (hx : x ∈ closedBall z u) (hy : y ∈ closedBall z u) (d : dist x y = u) :
      |‖f x - f y‖^2 - u^2| ≤ 10^6*e*u^2 := by
    simpa only [d, dist_eq_norm (f x)] using (distances he hs hu ha hx hy).2.2
  have step := hex_step hu' (τ := 10^6*e) (by positivity) (by linarith)
    (sqd hp hz dp) (sqd hr hz dr) (by rw [sub_sub_sub_cancel_right]; exact sqd hr hp dpr) sign
  obtain ⟨a,ha'⟩ := turn_to (p-z) (f p - f z)
  have m : dist (f p - f z) (rotP a (p-z)) ≤ 10^6*e*u := by
    rw [dist_comm, ha', abs_sub_comm, ← dist_eq_norm, ← dist_eq_norm]
    exact (distances he hs hu ha hp hz).1
  have n : dist (f r - f z) (rotP a (r-z)) ≤ 3*(10^6*e)*u := by
    have heq : r-z = rot6 (p-z) := by simp [r,p]
    rw [heq, rotP_rot6]
    refine (dist_triangle _ (rot6 (f p - f z)) _).trans ?_
    rw [rot6.isometry.dist_eq, dist_eq_norm (f r - f z)]
    linarith [dist_nonneg (x := f p - f z) (y := rotP a (p-z))]
  refine ⟨a, ?_⟩
  intro x hx
  have m' := project he hs hu ha hx hp (a := a) (by
    linarith [dist_nonneg (x := f p - f z) (y := rotP a (p-z))])
  have n' := project he hs hu ha hx hr n
  rw [show p-z = u • E by simp [p]] at m'
  rw [show r-z = u • rot6 E by simp [r]] at n'
  have h := two_axes hu' m' n'
  rw [← (rotP a).norm_map ((rotP a).symm _ - _), map_sub,
    LinearIsometryEquiv.apply_symm_apply] at h
  rw [← sub_sub]
  linarith

end Orient.Rigid
