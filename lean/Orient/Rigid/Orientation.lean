import Orient.Rigid.Inverse
import Orient.Rigid.Plane

/-! The sign of the oriented area is stable along a family of expanding
nearly equilateral triangles, even with a small additive error. -/
open LJ LJ.Local Set Metric
noncomputable section
namespace Orient.Rigid

def Almost (f : Plane → Plane) (e : ℝ) (B : Set Plane) :=
  ∀ x ∈ B, ∀ y ∈ B, |dist (f x) (f y) - dist x y| ≤ 10000*e*(dist x y+1)

def Side (r d : ℝ) := 0.98*r ≤ d ∧ d ≤ 1.02*r

private lemma side_sq {r d : ℝ} (hr : 0 ≤ r) (h : Side r d) :
    0.95*r^2 ≤ d^2 ∧ d^2 ≤ 1.05*r^2 := by
  have hl := pow_le_pow_left₀ (by positivity) h.1 2
  have hu := pow_le_pow_left₀ ((by positivity : 0 ≤ 0.98*r).trans h.1) h.2 2
  constructor <;> linarith [sq_nonneg r]

private lemma area {r : ℝ} (hr : 0 < r) {x y : Plane}
    (hx : Side r ‖x‖) (hy : Side r ‖y‖) (hxy : Side r (dist x y))
    (h : 0 < Local.cross x y) : 0.5*r^2 ≤ Local.cross x y := by
  obtain ⟨a,b⟩ := side_sq hr.le hx
  obtain ⟨c,d⟩ := side_sq hr.le hy
  rw [dist_eq_norm] at hxy
  obtain ⟨l,m⟩ := side_sq hr.le hxy
  rw [norm_sub_sq_real] at l m
  have lo : 0 ≤ inner ℝ x y := by linarith [sq_nonneg r]
  have hi : inner ℝ x y ≤ 0.6*r^2 := by linarith [sq_nonneg r]
  apply le_of_sq_le_sq _ h.le
  rw [cross_sq]
  have hh := mul_le_mul a c (by positivity) (sq_nonneg _)
  linarith [pow_le_pow_left₀ lo hi 2, show 0 ≤ r^4 by positivity]

private lemma keep_sign {r : ℝ} (hr : 0 < r) {x y x' y' : Plane}
    (hx : Side r ‖x‖) (hy : Side r ‖y‖) (hxy : Side r (dist x y))
    (h : 0 < Local.cross x y) (dx : dist x x' ≤ 0.05*r) (dy : dist y y' ≤ 0.05*r) :
    0 < Local.cross x' y' := by
  have hu : ‖x'‖ ≤ 2*r := by
    have := norm_le_norm_add_norm_sub x x'
    rw [← dist_eq_norm] at this
    linarith [hx.2]
  have a := mul_le_mul dx hy.2 (norm_nonneg _) (by positivity)
  have b := mul_le_mul hu dy dist_nonneg (by positivity)
  linarith [cross_change x y x' y', area hr hx hy hxy h, sq_pos_of_pos hr]

variable {f : Plane → Plane} {e : ℝ} {B : Set Plane}

private lemma image_side (ha : Almost f e B) (he : e ≤ 1/10^10)
    {x y : Plane} (hx : x ∈ B) (hy : y ∈ B) {r : ℝ} (hr : 0.001 ≤ r)
    (hd : 0.99*r ≤ dist x y ∧ dist x y ≤ 1.01*r) :
    Side r (dist (f x) (f y)) := by
  have h := mul_le_mul_of_nonneg_right he (show 0 ≤ dist x y + 1 by positivity)
  obtain ⟨l,u⟩ := abs_le.mp (ha _ hx _ hy)
  constructor <;> linarith [hd.1,hd.2]

set_option maxHeartbeats 600000 in
lemma orientation (hc : Convex ℝ B) (hf : Looks f e B) (ha : Almost f e B)
    (he : e ≤ 1/10^10) {x v w : Plane} {R : ℝ} (hR : 1 ≤ R) (hx : x ∈ B)
    (hv : 0.99 ≤ ‖v‖ ∧ ‖v‖ ≤ 1.01) (hw : 0.99 ≤ ‖w‖ ∧ ‖w‖ ≤ 1.01)
    (hd : 0.99 ≤ dist v w ∧ dist v w ≤ 1.01) (hp : 0 < Local.cross v w)
    (hy : x + R • v ∈ B) (hz : x + R • w ∈ B) :
    0 < Local.cross (f (x + R • v) - f x) (f (x + R • w) - f x) := by
  let I := Icc (0.001:ℝ) R
  let p (t : ℝ) (a : Plane) := x + t • a
  let d (t : ℝ) (a : Plane) := f (p t a) - f x
  have mem (a : Plane) (ha : x + R • a ∈ B) (t : ℝ) (ht : t ∈ I) : p t a ∈ B := by
    have h : 0 < R := by linarith
    have := hc.lineMap_mem hx ha (t := t/R) ⟨div_nonneg (by linarith [ht.1]) h.le,
      (div_le_one h).mpr ht.2⟩
    rwa [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ h.ne',
      add_comm] at this
  have sizes (t : ℝ) (ht : t ∈ I) (a : Plane) (hm : p t a ∈ B)
      (h : 0.99 ≤ ‖a‖ ∧ ‖a‖ ≤ 1.01) : Side t ‖d t a‖ := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    unfold d
    rw [← dist_eq_norm]
    apply image_side ha he hm hx ht.1
    unfold p
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
    constructor <;> nlinarith [h.1,h.2]
  have base : (0.001:ℝ) ∈ I := ⟨le_rfl, by linarith⟩
  apply propagate (P := fun t => 0 < Local.cross (d t v) (d t w))
    (convex_Icc (𝕜 := ℝ) (0.001:ℝ) R) (h := 0.00001) (by norm_num) base _ _ R
    ⟨by linarith, le_rfl⟩
  · obtain ⟨a, hrot⟩ := hf _ hx
    let U (v : Plane) := rotP a ((0.001:ℝ) • v)
    have init (v : Plane) (hm : p 0.001 v ∈ B) (hv : ‖v‖ ≤ 1.01) :
        dist (U v) (d 0.001 v) ≤ 0.05*0.001 := by
      have h := hrot _ hm (by
        unfold p
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith)
      unfold p at h
      rw [add_sub_cancel_left, dist_comm] at h
      exact h.trans (by linarith)
    refine keep_sign (by norm_num) ?_ ?_ ?_ ?_
      (init v (mem _ hy _ base) hv.2) (init w (mem _ hz _ base) hw.2)
    · unfold U
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (by norm_num)]
      constructor <;> linarith [hv.1,hv.2]
    · unfold U
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (by norm_num)]
      constructor <;> linarith [hw.1,hw.2]
    · unfold U
      rw [(rotP a).isometry.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm,
        Real.norm_of_nonneg (by norm_num)]
      constructor <;> linarith [hd.1,hd.2]
    · unfold U
      rw [rot_cross]
      simp only [Local.cross, PiLp.smul_apply, smul_eq_mul] at hp ⊢
      linarith
  · intro t ht s hs hts h
    have ht0 : 0 < t := by linarith [ht.1]
    have small (a : Plane) (hm : x + R • a ∈ B) (hu : ‖a‖ ≤ 1.01) :
        dist (d t a) (d s a) ≤ 0.05*t := by
      have ds : dist (p t a) (p s a) ≤ 0.00002 := by
        unfold p
        rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
        exact (mul_le_mul hts hu (norm_nonneg _) (by norm_num)).trans (by norm_num)
      unfold d
      rw [dist_sub_right]
      linarith [(abs_le.mp (hf.short (mem _ hm t ht) (mem _ hm s hs) (by linarith))).2, ht.1]
    refine keep_sign ht0 (sizes _ ht v (mem _ hy _ ht) hv) (sizes _ ht w (mem _ hz _ ht) hw)
      ?_ h (small _ hy hv.2) (small _ hz hw.2)
    unfold d
    rw [dist_sub_right]
    apply image_side ha he (mem _ hy _ ht) (mem _ hz _ ht) ht.1
    unfold p
    rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm,
      Real.norm_of_nonneg ht0.le]
    constructor <;> nlinarith [hd.1,hd.2]

end Orient.Rigid
