import Order.ExitDiscs
import Orient.Rec.Annuli

noncomputable section
open LJ Real MeasureTheory
open scoped Classical
namespace Orient.Rec

theorem void_volume {p : Period} {l : ℝ} {Y : Cloud} {P N : ℕ → Finset Plane} {d : ℕ → ℝ}
    (hl : 0 < l) (room : 2*l < p.L) (net : Hierarchy p d P N)
    (S : Finset (ℕ × Plane)) (sub : ∀ u ∈ S, u.2 ∈ centres p d N u.1)
    (voids : ∀ u ∈ S, ∃ w : Plane, 4*d u.1+l ≤ sepDist p u.2 w ∧
      sepDist p u.2 w + l ≤ 131072*d u.1 ∧ ∀ a ∈ Y, 3*l ≤ sepDist p w a.1) :
    ∃ D : Set Plane, MeasurableSet D ∧ D ⊆ p.domain ∧
      (∀ z ∈ D, ∀ a ∈ Y, 2*l ≤ sepDist p z a.1) ∧
      S.card * (Real.pi*l^2) = volume.real D := by
  choose! w lo hi far using voids
  let U (u : ℕ × Plane) := p.fold '' Metric.ball (w u) l
  have meas (u) : MeasurableSet (U u) := p.measurable_image measurableSet_ball
  have inside (u) : U u ⊆ p.domain := by
    rintro _ ⟨x,_,rfl⟩
    exact p.fold_mem x
  have near {u z} (hz : z ∈ U u) : sepDist p (w u) z < l := by
    obtain ⟨x,hx,rfl⟩ := hz
    rw [p.sep_symm]
    refine (p.sep_le _ _ (p.index x)).trans_lt ?_
    rw [Period.fold,sub_right_comm,sub_add_cancel,← dist_eq_norm]
    exact Metric.mem_ball.mp hx
  have ann (u) (hu : u ∈ S) : U u ⊆ band p (d u.1) u.2 := by
    intro z hz
    have back := p.sep_triangle u.2 z (w u)
    rw [p.sep_symm z (w u)] at back
    exact ⟨by linarith only [lo u hu,near hz,back],
      by linarith only [hi u hu,near hz,p.sep_triangle u.2 (w u) z]⟩
  have dis : (S : Set (ℕ × Plane)).PairwiseDisjoint U := by
    intro u hu v hv ne
    exact (net.disjoint (sub u hu) (sub v hv) ne).mono (ann u hu) (ann v hv)
  refine ⟨⋃ u ∈ S, U u,S.measurableSet_biUnion (fun u _ => meas u),
    Set.iUnion₂_subset (fun u _ => inside u),?_,?_⟩
  · intro z hz a ha
    obtain ⟨u,hu,hz⟩ := Set.mem_iUnion₂.mp hz
    linarith only [far u hu a ha,near hz,p.sep_triangle (w u) z a.1]
  have small (x : Plane) : p.SmallWindow (Metric.ball x l) := by
    intro y hy z hz
    rw [← dist_eq_norm]
    linarith only [dist_triangle_right y z x,Metric.mem_ball.mp hy,Metric.mem_ball.mp hz,room]
  have area (u) : volume.real (U u) = Real.pi*l^2 := by
    have vol : volume (Metric.ball (w u) l) = volume (U u) := by
      simpa only [Set.preimage_univ,Measure.restrict_apply_univ] using
        (p.preserving measurableSet_ball (small (w u))).measure_preimage
          MeasurableSet.univ.nullMeasurableSet
    rw [measureReal_def,← vol,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal hl.le,ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm]
  rw [measureReal_biUnion_finset dis (fun u _ => meas u)
    (fun u _ => ((measure_mono (inside u)).trans_lt p.domain_lt_top).ne)]
  simp only [area,Finset.sum_const,nsmul_eq_mul]

end Orient.Rec
