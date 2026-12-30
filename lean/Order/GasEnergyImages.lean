import Order.GasEnergyKernel

noncomputable section
open LJ LJ.Local LJ.Exp Filter Set Topology
open scoped Classical ContDiff
namespace Orient.Evo.Gas
open Thin

variable {ι : Type} {p : Period} {w : Window} {η : ℝ}

-- Keep the set of images as a parameter, so that the same estimates
-- apply after removing the central copy in a volume comparison.
abbrev Remote := {v : Lattice // v ∉ ({0} : Finset Lattice)}

def images (p : Period) (v : ι → Lattice) (f : Plane → ℝ) (x : Plane) :=
  ∑' i, f (x+p.shift (v i))

lemma images_sub (f : Plane → ℝ)
    (h : ∀ x, Summable fun i => f (x+p.shift i)) :
    images p id f - f = images p (Subtype.val : Remote → Lattice) f := by
  ext x
  have e := (h x).sum_add_tsum_subtype_compl {0}
  rw [Finset.sum_singleton,p.shift_zero,add_zero] at e
  exact sub_eq_iff_eq_add.mpr (e.symm.trans (add_comm _ _))

private lemma norm_series {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ι → Plane → F} {x : Plane} {R : ℝ}
    (hx : x ∈ Metric.ball (0 : Plane) R) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ k : ℕ, ∃ B : ι → ℝ, Summable B ∧
      ∀ i, ∀ z ∈ Metric.ball (0 : Plane) R, ‖iteratedFDeriv ℝ k (f i) z‖ ≤ B i)
    (j : ℕ) {g : ι → ℝ} {c : ℝ} (hg : HasSum g c)
    (h : ∀ i, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ g i) :
    ‖iteratedFDeriv ℝ j (fun z => ∑' i, f i z) x‖ ≤ c := by
  induction j generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at h ⊢
    exact tsum_of_norm_bounded hg h
  | succ j ih =>
    let D := fun i => fderiv ℝ (f i)
    obtain ⟨A,hA,ha⟩ := hb 0
    obtain ⟨B,hB,hb'⟩ := hb 1
    simp only [norm_iteratedFDeriv_zero] at ha
    simp only [norm_iteratedFDeriv_one] at hb'
    have he : fderiv ℝ (fun z => ∑' i, f i z) =ᶠ[𝓝 x] fun z => ∑' i, D i z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact (hasFDerivAt_tsum_of_isPreconnected (f := f) (f' := D) hB Metric.isOpen_ball
        (convex_ball _ _).isPreconnected
        (fun i z _ => ((hf i).differentiable (by simp) z).hasFDerivAt) hb' hx
        (Summable.of_norm_bounded hA fun i => ha i x hx) hy).fderiv
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ j).eq_of_nhds]
    refine ih (f := D) (fun i => (hf i).fderiv_right (by simp)) ?_ ?_
    · intro k
      simpa only [D,norm_iteratedFDeriv_fderiv] using hb (k+1)
    · simpa only [D,norm_iteratedFDeriv_fderiv] using h

namespace Kernel
variable (K : Kernel w η) {v : ι → Lattice}

lemma summable (hp : 4 < p.L) (x : Plane) :
    Summable fun i => K.f (x+p.shift i) := by
  obtain ⟨C,_,b⟩ := K.bound 0
  simp only [norm_iteratedFDeriv_zero] at b
  exact Summable.of_norm_bounded
    ((envelope_sum hp (by norm_num : (2:ℝ) < 6) x).mul_left C) fun i => b _

private lemma local_bound (hp : 4 < p.L) (hv : Function.Injective v)
    (j : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ B : ι → ℝ, Summable B ∧ ∀ i, ∀ x ∈ Metric.ball (0 : Plane) R,
      ‖iteratedFDeriv ℝ j (fun z => K.f (z+p.shift (v i))) x‖ ≤ B i := by
  obtain ⟨C,hC,b⟩ := K.bound j
  refine ⟨fun i => C * ((1+R)^(6:ℝ) * kd 6 (p.shift (v i))),
    (((shift_summable hp (by norm_num : (2:ℝ) < 6)).comp_injective hv).mul_left _).mul_left _,
    fun i x hx => ?_⟩
  rw [Metric.mem_ball,dist_zero_right] at hx
  rw [iteratedFDeriv_comp_add_right]
  refine (b _).trans (mul_le_mul_of_nonneg_left (kd_le_of (by norm_num : (0:ℝ) ≤ 6)
    (by positivity) ?_) hC.le)
  have h := norm_sub_le (x+p.shift (v i)) x
  rw [add_sub_cancel_left] at h
  nlinarith [norm_nonneg (x+p.shift (v i))]

lemma smooth_images [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (hp : 4 < p.L) (hv : Function.Injective v) : ContDiff ℝ ∞ (images p v K.f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have h := smooth_tsum_on (s := Metric.ball (0 : Plane) (‖x‖+1))
    (g := fun i z => K.f (z+p.shift (v i))) Metric.isOpen_ball
    (fun _ => (K.smooth.comp (contDiff_id.add contDiff_const)).contDiffOn)
    (fun j => K.local_bound hp hv j (by positivity))
  exact h.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball,dist_zero_right]; linarith))

lemma bound_images (hp : 4 < p.L) (hv : Function.Injective v)
    {j : ℕ} {C : ℝ} (h : ∀ z, ‖iteratedFDeriv ℝ j K.f z‖ ≤ C * kd 6 z) (x : Plane) :
    ‖iteratedFDeriv ℝ j (images p v K.f) x‖ ≤ C * images p v (kd 6) x := by
  have hx : x ∈ Metric.ball (0 : Plane) (‖x‖+1) := by
    rw [Metric.mem_ball,dist_zero_right]; exact lt_add_one _
  refine norm_series (f := fun i z => K.f (z+p.shift (v i))) hx
    (fun _ => K.smooth.comp (contDiff_id.add contDiff_const))
    (fun k => K.local_bound hp hv k (by positivity)) j
    (((envelope_sum hp (by norm_num : (2:ℝ) < 6) x).comp_injective hv).hasSum.mul_left C)
    (fun i => ?_)
  rw [iteratedFDeriv_comp_add_right]
  exact h _

def field : Option Period → Plane → ℝ
  | none => K.f
  | some p => images p id K.f

lemma field_smooth {q : Option Period} (h : ∀ p, q = some p → 4 < p.L) :
    ContDiff ℝ ∞ (K.field q) := by
  cases q with
  | none => exact K.smooth
  | some p => exact K.smooth_images (h p rfl) Function.injective_id

end Kernel
end Orient.Evo.Gas
