import Orient.Vib.Gra.Normalize
import Orient.Vib.Gra.Shallow

/-! A disc whose fourfold enlargement avoids the pins is entirely
covered by free stars. All statements use representatives of the given
periodic lift, without cutting along a seam. -/
noncomputable section
open LJ LJ.Local Filter Topology Orient.Concrete
open scoped Classical
namespace Orient.Vib

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ}

lemma lift_labels {z : Plane} (hz : z ∈ lifted b p y) :
    ∃ i : Root.Labels b, ∃ v, z = p.shift v + p.wrap (b.pos y i) := by
  simp only [lifted,Period.lift,Set.mem_iUnion,Set.mem_range] at hz
  obtain ⟨_,⟨⟨a,ha,rfl⟩,_⟩,v,rfl⟩ := hz
  rw [vertices_eq] at ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨i,v,rfl⟩

lemma free_in_disc {u : ℝ} {i : Fin b.free} (hl : 0 < l) (hu : 0 < u)
    (fixed : b.K = Finset.univ.image (fun j => p.wrap (b.pin j)))
    (d : i ∉ shallow p b y (5*u*l)) {z : Plane}
    (hz : z ∈ disc (p.lift (points (b.placed p y))) (y i) l (4*u)) :
    ∃ j : Fin b.free, ∃ v, z = p.shift v+p.wrap (y j) := by
  obtain ⟨j,v,hv⟩ := lift_labels (y := y) hz.1
  cases j with
  | inr j => exact ⟨j,v,hv⟩
  | inl j =>
    let a := p.wrap (b.pin j)
    change z = p.shift v+a at hv
    have he : sepDist p (y i) a ≤ ‖z-y i‖ := by
      apply (sep_le _ _ _ (0-v)).trans_eq
      rw [show p.shift (0-v) = -p.shift v by
        unfold Period.shift; rw [← triPoint_sub,triPoint_zero,zero_sub,map_neg],
        norm_sub_rev z]
      congr 1
      linear_combination (norm := abel) hv
    have h := Metric.mem_closedBall.mp hz.2
    rw [dist_eq_norm] at h
    refine (d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      a,?_,he.trans_lt (by linarith [mul_pos hu hl])⟩)).elim
    rw [fixed]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

def Atlas (b : Record) (p : Period) (y : b.Space) (l : ℝ) :=
  ∀ i : Fin b.free, ∀ u : ℝ, 10 ≤ u → i ∉ shallow p b y (5*u*l) →
    Nonempty (DiscChart (p.lift (points (b.placed p y))) (y i) l u)

theorem free_atlas (cover : DiscCoverage q) (hl : 0 < l)
    (fixed : b.K = Finset.univ.image (fun j => p.wrap (b.pin j)))
    (stars : ∀ i, Good l q (lifted b p y) (p.wrap (y i))) : Atlas b p y l := by
  intro i u hu d
  have hz : y i ∈ lifted b p y := by
    obtain ⟨v,hv⟩ := (wrap_spec p (y i)).2
    rw [hv]
    exact (lift_shift _ _ _ _).mpr (stars i).1
  apply cover _ _ _ _ hl hu hz
  intro z hz
  obtain ⟨j,v,rfl⟩ := free_in_disc hl (by linarith : 0 < u) fixed d hz
  exact good_shift (stars j) v

lemma chart_range (w : Window) : ∀ᶠ a in table w, DiscCoverage a.analytic := by
  obtain ⟨q,hq,charts⟩ := disc_coverage Rigid.charts
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  filter_upwards [knobs_large (by decide : 2 < 26) q⁻¹] with h hh
  have hp := (inv_pos.mpr hq).trans hh
  refine .of_forall fun _ _ _ => charts (h 2)⁻¹ (inv_pos.mpr hp) ?_
  exact (inv_le_comm₀ hp hq).mpr hh.le

end Orient.Vib
