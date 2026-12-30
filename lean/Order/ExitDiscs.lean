import Orient.Rec.Period
import Orient.Evo.Period
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
open LJ Real MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Rec

theorem exit_discs {p : Period} {r M : ℝ} (hr : 0 < r) (room : 2*r < p.L)
    (S : Finset Plane)
    (apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*r ≤ sepDist p x y)
    (f : Plane → ℝ) (int : IntegrableOn f p.domain)
    (nn : ∀ z ∈ p.domain, 0 ≤ f z)
    (hit : ∀ x ∈ S, ∀ z ∈ p.domain, sepDist p x z < r → M ≤ f z) :
    S.card * (Real.pi*r^2*M) ≤ ∫ z in p.domain, f z := by
  let D (x : Plane) := p.fold '' Metric.ball x r
  have meas (x) : MeasurableSet (D x) := p.measurable_image measurableSet_ball
  have sub (x) : D x ⊆ p.domain := by
    rintro _ ⟨u,_,rfl⟩
    exact p.fold_mem u
  have small (x : Plane) : p.SmallWindow (Metric.ball x r) := by
    intro u hu v hv
    rw [← dist_eq_norm]
    have h := dist_triangle u x v
    rw [dist_comm x v] at h
    linarith only [h,Metric.mem_ball.mp hu,Metric.mem_ball.mp hv,room]
  have area (x) : volume.real (D x) = Real.pi*r^2 := by
    have vol : volume (Metric.ball x r) = volume (D x) := by
      simpa only [preimage_univ,Measure.restrict_apply_univ] using
        (p.preserving measurableSet_ball (small x)).measure_preimage
          MeasurableSet.univ.nullMeasurableSet
    rw [measureReal_def,← vol,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm]
  have near {x z} (hz : z ∈ D x) : sepDist p x z < r := by
    obtain ⟨u,hu,rfl⟩ := hz
    rw [p.sep_symm]
    refine (p.sep_le _ _ (p.index u)).trans_lt ?_
    rw [Period.fold,sub_right_comm,sub_add_cancel,← dist_eq_norm]
    exact Metric.mem_ball.mp hu
  have dis : (S : Set Plane).PairwiseDisjoint D := by
    intro x hx y hy ne
    refine disjoint_left.mpr fun z h₁ h₂ => ?_
    have h := (apart x hx y hy ne).trans (p.sep_triangle x z y)
    rw [p.sep_symm z y,two_mul] at h
    exact (add_lt_add (near h₁) (near h₂)).not_ge h
  let g (x : Plane) := (D x).indicator (fun _ => M)
  have ig (x) (_ : x ∈ S) : IntegrableOn (g x) p.domain :=
    (integrableOn_const (C := M) p.domain_lt_top.ne).indicator (meas x)
  have each (x) : (∫ z in p.domain, g x z) = Real.pi*r^2*M := by
    unfold g
    rw [setIntegral_indicator (meas x),inter_eq_right.mpr (sub x),setIntegral_const,
      smul_eq_mul,area]
  have point (z) (hz : z ∈ p.domain) : (∑ x ∈ S, g x z) ≤ f z := by
    by_cases h : ∃ x ∈ S, z ∈ D x
    · obtain ⟨x,hx,hzx⟩ := h
      rw [Finset.sum_eq_single_of_mem x hx]
      · rw [show g x z = M from indicator_of_mem hzx _]
        exact hit x hx z hz (near hzx)
      intro y hy ne
      exact indicator_of_notMem (fun hzy => disjoint_left.mp (dis hy hx ne) hzy hzx) _
    rw [Finset.sum_eq_zero fun x hx => indicator_of_notMem (fun hzx => h ⟨x,hx,hzx⟩) _]
    exact nn z hz
  have total := setIntegral_mono_on (integrable_finsetSum S ig) int p.domain_measurable point
  rw [integral_finsetSum S ig,Finset.sum_congr rfl (fun x _ => each x),
    Finset.sum_const,nsmul_eq_mul] at total
  exact total

end Orient.Rec
