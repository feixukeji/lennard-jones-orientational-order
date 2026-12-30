import Order.Sections

noncomputable section
open LJ LJ.Local Metric Set
namespace Orient.Rigid

theorem field_geometry {q u : ℝ} {S : Set Plane} {z : Plane} {g : Plane → Patch}
    (h₀ : 0 ≤ q) (hq : q ≤ 1/10^24) (hu : 10 ≤ u)
    (good : Safe q S z u) (hg : Field q S z u g) :
    let D := S ∩ closedBall z u
    let v := fun x => (g x).label
    let b := (g z).val z
    ∃ θ : ℝ, InjOn v D ∧
      (∀ x ∈ D, ‖T (v x) - (b + rotP θ (x-z))‖ ≤ 10^10 * Real.sqrt q * u) ∧
      (∀ x ∈ D, ∀ y ∈ D, near 1 x y ↔ hex (v y - v x) = 1) ∧
      (∀ x ∈ D, ∀ y ∈ D, ∀ w ∈ D, near 1 x y → near 1 x w → near 1 y w →
        0 < Local.cross (y-x) (w-x) → 0 < Local.cross (T (v y-v x)) (T (v w-v x))) ∧
      ((g z).label = 0 → ‖b‖ ≤ 0.62) := by
  intro D v b
  unfold Field at hg
  let f := fun p => (g p).val p
  have sub : closedBall z u ⊆ closedBall z (3*u) := closedBall_subset_closedBall (by linarith)
  have eq (x : Plane) (hx : x ∈ D) : f x = T (v x) := by
    have hv := hg.valid x (sub hx.2)
    have site : (g x).site = x := by
      by_contra he
      linarith [site_sep (by linarith) hv.1.good hx.1 (Ne.symm he), hv.2]
    simp [f, v, Patch.val, site]
  have hf : Looks f (47*q) (closedBall z (3*u)) := by
    intro x hx
    refine ⟨(g x).angle, ?_⟩
    intro y hy d
    have h : Patch.Match q (g x) (g y) := hg.link x hx y hy d
    rw [← Patch.shift, show f x = (g x).val x from rfl, dist_sub_right, dist_comm]
    exact Patch.Match.close h₀ h (by linarith [(hg.valid y hy).2])
  have he : 47*q ≤ 1/10^10 := by linarith
  have ha := (inverse_bounds hu (by positivity) he hf).2
  have looks : Looks f (47*q) (closedBall z u) := by
    intro x hx
    obtain ⟨a,h⟩ := hf x (sub hx)
    exact ⟨a,fun y hy => h y (sub hy)⟩
  have localGood (x : Plane) (hx : x ∈ D) : Good 1 q S x :=
    good x ⟨hx.1, closedBall_subset_closedBall (show u ≤ 4*u by linarith) hx.2⟩
  obtain ⟨θ,hθ⟩ := motion (by positivity) he hu ha looks
  obtain ⟨inj,edges⟩ := combinatorics hq localGood eq ha
  refine ⟨θ, inj, ?_, edges, signs hq localGood eq ha looks, ?_⟩
  · intro x hx
    rw [← eq x hx]
    have hq' : q ≤ Real.sqrt q := by nlinarith [Real.sq_sqrt h₀, Real.sqrt_nonneg q]
    exact (hθ x hx.2).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · intro h
    have hz := hg.valid z (mem_closedBall_self (by linarith))
    simpa only [b, Patch.val, h, show T 0 = 0 from triPoint_zero 1, zero_add,
      LinearIsometryEquiv.norm_map, dist_eq_norm] using hz.2

end Orient.Rigid
