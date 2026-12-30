import Orient.Rigid.Spread

/-! Approximate inverse for a map which agrees with some rotation, up to
additive error `e`, on every short segment. No continuity is needed. -/
open LJ LJ.Local Metric Set
noncomputable section
namespace Orient.Rigid

def Looks (f : Plane → Plane) (e : ℝ) (B : Set Plane) : Prop :=
  ∀ x ∈ B, ∃ a, ∀ y ∈ B, dist x y ≤ 1/100 →
    dist (f y - f x) (rotP a (y-x)) ≤ e

variable {u e : ℝ} {z : Plane} {f : Plane → Plane} {B : Set Plane}

lemma Looks.short (hf : Looks f e B) {x y : Plane} (hx : x ∈ B) (hy : y ∈ B)
    (hd : dist x y ≤ 1/100) : |dist (f x) (f y) - dist x y| ≤ e := by
  obtain ⟨a, ha⟩ := hf x hx
  have h' := ha y hy hd
  rw [dist_eq_norm] at h'
  have h := (abs_norm_sub_norm_le (f y - f x) (rotP a (y-x))).trans h'
  rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm, ← dist_eq_norm, dist_comm y,
    dist_comm (f y)] at h
  exact h

lemma Looks.upper (hf : Looks f e B) (hc : Convex ℝ B) (he : 0 ≤ e)
    {x y : Plane} (hx : x ∈ B) (hy : y ∈ B) :
    dist (f x) (f y) ≤ dist x y + (dist x y / (1/100) + 1) * e :=
  chain_bound hc (by norm_num) he
    (fun _ a _ b d => sub_le_iff_le_add'.mp (abs_le.mp (hf.short a b d)).2) hx hy

private def Back (f : Plane → Plane) (z : Plane) (u e : ℝ) (p x : Plane) :=
  x ∈ closedBall z (3*u) ∧ dist (f x) p ≤ e

private def Link (e : ℝ) (p x q y : Plane) := dist x y ≤ dist p q + 3*e

private lemma tighten (hf : Looks f e (closedBall z (3*u))) {p x q y : Plane}
    (hx : Back f z u e p x) (hy : Back f z u e q y) (hd : dist x y ≤ 1/100) :
    Link e p x q y := by
  unfold Link
  linarith [(abs_le.mp (hf.short hx.1 hy.1 hd)).1, hx.2, hy.2,
    dist_triangle4_right (f x) (f y) p q]

private lemma back_section (hu : 10 ≤ u) (he : 0 ≤ e) (hδ : e ≤ 1/10^10)
    (hf : Looks f e (closedBall z (3*u))) :
    ∃ g, SectionOn (f z) (3*u/2) (1/1000) (Back f z u e) (Link e) z g := by
  refine spread (by linarith) (by norm_num) _ _
    ⟨mem_closedBall_self (by linarith), by simpa⟩ ?_ ?_ ?_
  · intro p x _
    unfold Link; rw [dist_self, dist_self]; linarith
  · intro r hr hr' g hg p hp q _ hd
    have hx := hg.valid _ hp
    have hbound := chain_bound (convex_closedBall (f z) r) (h := 1/1000) (by norm_num)
      (e := 3*e) (by positivity) (f := g) hg.link hp (mem_closedBall_self hr)
    rw [hg.start] at hbound
    have hrad : dist (g p) z ≤ 2*u := by
      have h₁ := (mem_closedBall.mp hp).trans hr'
      have h₂ := mul_le_mul_of_nonneg_left hδ (show 0 ≤ dist p (f z) / (1/1000) + 1 by positivity)
      linarith
    obtain ⟨a, ha⟩ := hf _ hx.1
    let y := g p + (rotP a).symm (q - f (g p))
    have hy : dist (g p) y ≤ 1/100 := by
      unfold y
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map,
        ← dist_eq_norm, dist_comm]
      linarith [dist_triangle (f (g p)) p q, hx.2]
    have hym : y ∈ closedBall z (3*u) := mem_closedBall.mpr (by
      linarith [dist_triangle_left y z (g p), dist_comm (g p) y, dist_comm (g p) z])
    have hback : Back f z u e q y := by
      refine ⟨hym, ?_⟩
      have eq : rotP a (y - g p) = q - f (g p) := by simp [y]
      have := ha y hym hy
      rwa [eq, dist_sub_right] at this
    exact ⟨y, hback, tighten hf hx hback hy⟩
  · intro p b q c x d y a _ _ hd ha h₁ h₂ h₃ _ l₁ l₂ l₃
    apply tighten hf hd ha
    unfold Link at l₁ l₂ l₃
    linarith [dist_triangle4_right d a b c, dist_comm d b, dist_comm a c]

lemma inverse_bounds (hu : 10 ≤ u) (he : 0 ≤ e) (hδ : e ≤ 1/10^10)
    (hf : Looks f e (closedBall z (3*u))) :
    (∀ p ∈ closedBall (f z) (3*u/2), ∃ y, dist (f y) p ≤ e ∧
      dist y z ≤ dist p (f z) + 5000*e*u) ∧
    (∀ x ∈ closedBall z u, ∀ y ∈ closedBall z u,
      |dist (f x) (f y) - dist x y| ≤ 10000*e*(dist x y+1)) := by
  obtain ⟨g, hg⟩ := back_section hu he hδ hf
  have hz : z ∈ closedBall z u := mem_closedBall_self (by linarith)
  have sub : closedBall z u ⊆ closedBall z (3*u) := closedBall_subset_closedBall (by linarith)
  have up := fun {x y : Plane} (hx : x ∈ closedBall z u) (hy : y ∈ closedBall z u) =>
    hf.upper (convex_closedBall _ _) he (sub hx) (sub hy)
  have maps (x : Plane) (hx : x ∈ closedBall z u) : f x ∈ closedBall (f z) (3*u/2) := by
    refine mem_closedBall.mpr ?_
    have := mul_le_mul_of_nonneg_left hδ (show 0 ≤ dist x z / (1/100) + 1 by positivity)
    linarith [up hx hz, mem_closedBall.mp hx]
  have back := fun {p q : Plane} (hp : p ∈ closedBall (f z) (3*u/2))
      (hq : q ∈ closedBall (f z) (3*u/2)) =>
    chain_bound (convex_closedBall _ _) (h := 1/1000) (by norm_num)
      (e := 3*e) (by positivity) (f := g) hg.link hp hq
  refine ⟨?_, ?_⟩
  · intro p hp
    refine ⟨g p, (hg.valid _ hp).2, ?_⟩
    have := back hp (mem_closedBall_self (by linarith))
    rw [hg.start] at this
    linarith [mul_le_mul_of_nonneg_right (mem_closedBall.mp hp) he,
      mul_le_mul_of_nonneg_left hu he]
  have gf : ∀ x ∈ closedBall z u, dist (g (f x)) x ≤ 2*e := by
    refine propagate (convex_closedBall z u) (h := 1/2000) (by norm_num) hz
      (by rw [hg.start, dist_self]; positivity) ?_
    intro x hx y hy hd h
    have d : dist (f x) (f y) ≤ 1/1000 := by
      linarith [(abs_le.mp (hf.short (sub hx) (sub hy) (by linarith))).2]
    have l : dist (g (f x)) (g (f y)) ≤ dist (f x) (f y) + 3*e :=
      hg.link _ (maps x hx) _ (maps y hy) d
    have d' : dist (g (f y)) y ≤ 1/100 := by
      linarith [dist_triangle4_right (g (f y)) y (g (f x)) x, dist_comm (g (f x)) (g (f y)),
        dist_comm x y]
    have v := hg.valid _ (maps y hy)
    linarith [(abs_le.mp (hf.short v.1 (sub hy) d')).1, v.2]
  intro x hx y hy
  have lo := back (maps x hx) (maps y hy)
  have coarse : dist (f x) (f y) ≤ 2*dist x y + 1 := by
    have := mul_le_mul_of_nonneg_left hδ (show 0 ≤ dist x y / (1/100) + 1 by positivity)
    linarith [up hx hy, dist_nonneg (x := x) (y := y)]
  have d := mul_le_mul_of_nonneg_right coarse he
  have d' := mul_nonneg (dist_nonneg (x := x) (y := y)) he
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [gf x hx, gf y hy, dist_triangle4_right x y (g (f x)) (g (f y)),
      dist_comm x (g (f x)), dist_comm y (g (f y))]
  · linarith [up hx hy]

end Orient.Rigid
