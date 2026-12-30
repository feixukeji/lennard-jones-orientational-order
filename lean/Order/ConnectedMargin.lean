import Order.JoinCharts
import Order.LeafImage

noncomputable section
open LJ LJ.Local Set Metric
open scoped Classical
namespace Orient.Rec.Fibre

private lemma next_margin_site {S D : Set Plane} {l q : ℝ} {f : Plane → Lattice}
    (a : Slice S D l q f) (lo : 0 < q) {z c : Plane} (mz : z ∈ D)
    (hc : dist c z ≤ 0.63*l) : ∃ w ∈ S, dist c w ≤ 0.62*l := by
  have scale (u v : Plane) (t : ℝ) :
      dist (l⁻¹ • u) (l⁻¹ • v) ≤ t ↔ dist u v ≤ t*l := by
    rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr a.pos).le, inv_mul_le_iff₀ a.pos,
      mul_comm l]
  obtain ⟨θ, fit⟩ := Rigid.some_fit lo.le (by linarith [a.small])
    (Concrete.Code.rescale_good a.pos (a.good z mz))
  obtain ⟨_, ⟨w, mw, rfl⟩, dw⟩ :=
    Rigid.next_site a.small fit (l⁻¹ • c) ((scale _ _ _).mpr hc)
  exact ⟨w, mw, (scale _ _ _).mp dw⟩

theorem connected_margin {S D : Set Plane} {l q : ℝ} {f : Plane → Lattice}
    (a : Slice S D l q f) (lo : 0 < q)
    {x y : Plane} (mx : x ∈ D) (my : y ∈ D)
    (buffer : ∀ c ∈ segment ℝ x y, ∀ z ∈ S, dist z c ≤ 4*l → z ∈ D) :
    Relation.ReflTransGen (LinkedSites S D l) x y := by
  have hl := a.pos
  have inside (c) (mc : c ∈ segment ℝ x y) (z) (mz : z ∈ S) (d : dist c z ≤ 0.62*l) :
      InteriorSite S D l z := by
    refine ⟨buffer c mc z mz (by rw [dist_comm]; linarith), fun w mw h => buffer c mc w mw ?_⟩
    have e := h.2
    rw [← dist_eq_norm] at e
    exact (dist_triangle_right w c z).trans (by linarith)
  have extend {z w} (iz : InteriorSite S D l z) (iw : InteriorSite S D l w)
      (path : Relation.ReflTransGen (LinkedSites S D l) x z) (d : dist w z ≤ 13/10*l) :
      Relation.ReflTransGen (LinkedSites S D l) x w := by
    by_cases h : w = z
    · rwa [h]
    exact path.tail ⟨iz, iw, h, by rwa [← dist_eq_norm]⟩
  have reach : ∀ c ∈ segment ℝ x y, ∃ z, InteriorSite S D l z ∧ dist c z ≤ 0.62*l ∧
      Relation.ReflTransGen (LinkedSites S D l) x z := by
    have start := left_mem_segment ℝ x y
    have dx : dist x x ≤ 0.62*l := by rw [dist_self]; positivity
    refine Rigid.propagate (convex_segment x y) (h := l/100) (by positivity) start
      ⟨x, inside x start x (a.good x mx).1 dx, dx, .refl⟩ ?_
    rintro c _ b mb step ⟨z, iz, dz, path⟩
    have db : dist b z ≤ 0.63*l := (dist_triangle_left b z c).trans (by linarith)
    obtain ⟨w, mw, dw⟩ := next_margin_site a lo iz.1 db
    have iw := inside b mb w mw dw
    exact ⟨w, iw, dw, extend iz iw path ((dist_triangle_left w z b).trans (by linarith))⟩
  have last := right_mem_segment ℝ x y
  obtain ⟨z, iz, dz, path⟩ := reach y last
  have iy := inside y last y (a.good y my).1 (by rw [dist_self]; positivity)
  exact extend iz iy path (by linarith)

end Orient.Rec.Fibre
