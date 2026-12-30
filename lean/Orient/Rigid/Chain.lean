import Orient.Rigid.Averaging

/-! Compare a value to its inward displacement by a bounded number of
steps; the entire chain is paid for by one weighted integral. -/
open LJ MeasureTheory Metric Set AffineMap
noncomputable section
namespace Orient.Rigid

private lemma chain {x y : Plane} {F : Plane → ℂ} {r A : ℝ}
    (n : ℕ) (hd : dist x y ≤ n*r)
    (bound : ∀ p ∈ segment ℝ x y, ∀ q ∈ segment ℝ x y, dist q p ≤ r →
      dist (F p) (F q) ≤ A) :
    dist (F x) (F y) ≤ n * A := by
  induction n generalizing y with
  | zero =>
    have : x = y := dist_le_zero.mp (by simpa using hd)
    simp [this]
  | succ n ih =>
    push_cast at hd ⊢
    let t := (n:ℝ)/(n+1)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨by unfold t; positivity,
      (div_le_one (by positivity)).mpr (by linarith)⟩
    let p := lineMap x y t
    have hp : p ∈ segment ℝ x y := lineMap_mem_segment ℝ _ _ ht
    have sub := (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hp
    have he : t*(n+1:ℝ) = n := div_mul_cancel₀ _ (by positivity)
    have a := mul_le_mul_of_nonneg_left hd ht.1
    have b := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht.2)
    rw [← mul_assoc, he] at a
    rw [← mul_assoc,sub_mul _ _ ((n:ℝ)+1),he] at b
    have l := ih (y := p) (by rw [dist_left_lineMap,Real.norm_of_nonneg ht.1]; exact a)
      (fun u hu v hv => bound u (sub hu) v (sub hv))
    have u := bound p hp y (right_mem_segment _ _ _) (by
      rw [dist_right_lineMap,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith)
    linarith [dist_triangle (F x) (F p) (F y)]

variable {D : Set Plane} {F : Plane → ℂ} {a R : ℝ}

def stepCost (a : ℝ) := (64 * 64^2) / (a^2 * area₁)

lemma stepCost_pos (ha : 0 < a) : 0 < stepCost a := by
  have := area_pos
  unfold stepCost
  positivity

def proximity (D : Set Plane) (a : ℝ) :=
  ∀ p y : Plane, dist y p ≤ 6*(a * depth D p) →
      |depth D y - depth D p| ≤ depth D p / 2

private lemma step_estimate (h : Body D) (hf : Hol F D) (ha : 0 < a) (ha' : a ≤ 1)
    (hR : 1 ≤ R) (hl : proximity D a) {x : Plane} (hx : x ∈ D)
    (travel : dist x (destination D x) ≤ R * depth D x)
    (iw : IntegrableOn (weight D (2*(R+6)) (errSq F) x) D)
    (p : Plane) (hp : p ∈ segment ℝ x (destination D x))
    (q : Plane) (hq : dist q p ≤ a * depth D x) :
    dist (F p) (F q)^2 ≤ stepCost a * ∫ y in D, weight D (2*(R+6)) (errSq F) x y := by
  let r := a * depth D x
  let S := closedBall p (6*r)
  let B := 2*(R+6)
  have hx' := h.pos hx
  have hr : 0 < r := mul_pos ha hx'
  obtain ⟨dl,du⟩ := h.segment_depth hx hp
  have close (y : Plane) (hy : y ∈ S) :
      depth D x / 2 ≤ depth D y ∧ depth D y ≤ 64*depth D x := by
    have d := mem_closedBall.mp hy
    have a₁ : r ≤ a * depth D p := mul_le_mul_of_nonneg_left dl ha.le
    obtain ⟨l,u⟩ := abs_le.mp (hl p y (by linarith))
    constructor <;> linarith
  have sub : S ⊆ D := fun y hy => h.pos_iff.mp (by linarith [(close y hy).1])
  have cover (y : Plane) (hy : y ∈ S) : dist x y ≤ B * depth D y := by
    have hh := (mem_closedBall.mp (segment_subset_closedBall_left _ _ hp)).trans travel
    have l := mul_le_mul_of_nonneg_left (close y hy).1 (show 0 ≤ R+6 by linarith)
    have m : r ≤ depth D x := mul_le_of_le_one_left hx'.le ha'
    unfold B
    linarith [mem_closedBall.mp hy,dist_triangle_left x y p,dist_comm y p]
  have dom : (∫ y in S, errSq F y) ≤ (64*depth D x)^2 *
      ∫ y in D, weight D B (errSq F) x y := by
    rw [← integral_const_mul]
    have ic := iw.const_mul ((64*depth D x)^2)
    refine le_trans ?_ (setIntegral_mono_set ic (.of_forall fun y =>
      mul_nonneg (sq_nonneg _) (weight_pos (fun _ => sq_nonneg _) _ _ _ _)) (.of_forall sub))
    apply setIntegral_mono_on (hf.err_int sub) (IntegrableOn.mono_set ic sub) measurableSet_closedBall
    intro y hy
    change errSq F y ≤ _ * weight D B (errSq F) x y
    simp only [weight,cover y hy,ite_true]
    rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (h.pos (sub hy))),
      mul_comm (errSq F y)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (h.pos (sub hy)).le (close y hy).2 2) (sq_nonneg _)
  have ho := (hf.osc hr sub hq).1
  have hp' := area_pos
  have j := le_trans ho (mul_le_mul_of_nonneg_left dom (by norm_num : (0:ℝ) ≤ 64))
  rw [stepCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx')
  unfold r B at j
  linarith

theorem chain_estimate (h : Body D) (hf : Hol F D) (ha : 0 < a) (ha' : a ≤ 1)
    (hR : 1 ≤ R) (hl : proximity D a) {x : Plane} (hx : x ∈ D)
    (travel : dist x (destination D x) ≤ R * depth D x)
    (iw : IntegrableOn (weight D (2*(R+6)) (errSq F) x) D) {n : ℕ} (hn : R/a ≤ n) :
    dist (F x) (F (destination D x))^2 ≤
      (n:ℝ)^2 * stepCost a * ∫ y in D, weight D (2*(R+6)) (errSq F) x y := by
  let L := stepCost a * ∫ y in D, weight D (2*(R+6)) (errSq F) x y
  have hd := h.pos hx
  have hL : 0 ≤ L := mul_nonneg (stepCost_pos ha).le
    (integral_nonneg (weight_pos (fun _ => sq_nonneg _) _ _ _))
  have hn' : dist x (destination D x) ≤ n*(a*depth D x) := by
    rw [← mul_assoc]
    exact travel.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hn) hd.le)
  have bound := chain n hn' (F := F) (A := Real.sqrt L)
    (fun p hp q _ hq => (Real.le_sqrt dist_nonneg hL).mpr
      (step_estimate h hf ha ha' hR hl hx travel iw p hp q hq))
  have := pow_le_pow_left₀ dist_nonneg bound 2
  rw [mul_pow, Real.sq_sqrt hL] at this
  rw [mul_assoc]
  exact this

end Orient.Rigid
