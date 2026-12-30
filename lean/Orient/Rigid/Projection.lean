import Orient.Rigid.Rows
import Orient.Rigid.Curl
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Project the first row of the gradient onto divergence-free fields.
The clockwise turn of the second row is an admissible competitor. -/
open LJ LJ.Local Set MeasureTheory Filter
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace Orient.Rigid

abbrev Fields (D : Set Plane) := Lp Plane 2 (volume.restrict D)
def rows (f : Plane → Plane) (i : Fin 2) (x : Plane) := row (fderiv ℝ f x) i

def WeakCR (D : Set Plane) (H : Plane → Plane) :=
  ∀ φ, Test D φ →
    (∫ x in D, ⟪H x, grad φ x⟫) = 0 ∧ (∫ x in D, ⟪H x, rotJ (grad φ x)⟫) = 0

private def gradients (D : Set Plane) : Set (Fields D) :=
  {w | ∃ φ, Test D φ ∧ w =ᵐ[volume.restrict D] grad φ}

variable {D : Set Plane} {f : Plane → Plane} {K : ℝ≥0}

private lemma grad_row (ho : IsOpen D) (hf : LipschitzOnWith K f D) (i : Fin 2) :
    ∃ g : Plane → ℝ, (∃ C, LipschitzWith C g) ∧
      rows f i =ᵐ[volume.restrict D] grad g := by
  let p : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  obtain ⟨g,hg,he⟩ := (p.lipschitzWith.comp_lipschitzOnWith hf).extend_real
  refine ⟨g, ⟨_,hg⟩, ?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet,
    hf.ae_differentiableWithinAt (μ := volume) ho.measurableSet] with x hx hd
  have heq : p ∘ f =ᶠ[𝓝 x] g := by
    filter_upwards [ho.mem_nhds hx] with y hy using he hy
  have hd' := hd.differentiableAt (ho.mem_nhds hx)
  unfold grad
  rw [← heq.fderiv_eq, fderiv_comp x p.differentiableAt hd', p.fderiv]
  rfl

lemma rows_lp (hb : Bornology.IsBounded D) (ho : IsOpen D)
    (hf : LipschitzOnWith K f D) (i : Fin 2) : MemLp (rows f i) 2 (volume.restrict D) := by
  have c : LipschitzWith 1 (fun A : Op => row A i) := by
    apply LipschitzWith.of_dist_le_mul
    intro A B
    rw [dist_eq_norm, dist_eq_norm, ← row_sub]
    simpa using norm_row (A-B) i
  let _ : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine MemLp.of_bound (c.continuous.measurable.comp (measurable_fderiv ℝ f)).aestronglyMeasurable
    K ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact (norm_row _ _).trans (norm_fderiv_le_of_lipschitzOn ℝ (ho.mem_nhds hx) hf)

private lemma turn_lp {w : Plane → Plane} (hw : MemLp w 2 (volume.restrict D)) :
    MemLp (fun x => rotJ (w x)) 2 (volume.restrict D) :=
  hw.mono (rotJ.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
    (Eventually.of_forall fun _ => (rotJ.norm_map _).le)

private lemma orth {g : Plane → ℝ} (hg : ∃ C, LipschitzWith C g) (w : Fields D)
    (he : w =ᵐ[volume.restrict D] fun x => rotJ (grad g x)) :
    w ∈ (Submodule.span ℝ (gradients D))ᗮ := by
  obtain ⟨_,hg⟩ := hg
  rw [Submodule.mem_orthogonal']
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨φ,hφ,hv⟩ := hv
    rw [L2.inner_def, ← grad_curl hg hφ]
    apply integral_congr_ae
    filter_upwards [he,hv] with x hx hx'
    rw [hx,hx']
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
  | smul a b _ hb => rw [inner_smul_right,hb,mul_zero]

private lemma l2_diff (u v : Fields D) {a b : Plane → Plane}
    (ha : u =ᵐ[volume.restrict D] a) (hb : v =ᵐ[volume.restrict D] b) :
    ‖u-v‖^2 = ∫ x in D, ‖a x - b x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha,hb,Lp.coeFn_sub u v] with x hx hy h
  rw [real_inner_self_eq_norm_sq,h,Pi.sub_apply,hx,hy]

theorem project_gradient (hb : Bornology.IsBounded D) (ho : IsOpen D)
    (hf : LipschitzOnWith K f D) :
    ∃ H : Plane → Plane, MemLp H 2 (volume.restrict D) ∧ WeakCR D H ∧
      (∫ x in D, ‖rows f 0 x - H x‖^2) ≤ 4 * ∫ x in D, energy f x := by
  let N := (Submodule.span ℝ (gradients D))ᗮ
  have hr := rows_lp hb ho hf
  let u := (hr 0).toLp _
  let v := (turn_lp (hr 1)).toLp _
  have hu : u =ᵐ[volume.restrict D] rows f 0 := (hr 0).coeFn_toLp
  have hv : v =ᵐ[volume.restrict D] fun x => rotJ (rows f 1 x) := (turn_lp (hr 1)).coeFn_toLp
  obtain ⟨g,⟨_,hg⟩,eg⟩ := grad_row ho hf 0
  obtain ⟨k,hk,ek⟩ := grad_row ho hf 1
  have vn : v ∈ N := orth hk v (hv.trans (ek.mono fun _ h => congrArg rotJ h))
  let w := N.starProjection u
  refine ⟨w, Lp.memLp w, ?_, ?_⟩
  · intro φ hφ
    have hp := hφ.grad_lp
    let p := hp.toLp _
    have hpe : p =ᵐ[volume.restrict D] grad φ := hp.coeFn_toLp
    let r := (turn_lp hp).toLp _
    have hre : r =ᵐ[volume.restrict D] fun x => rotJ (grad φ x) := (turn_lp hp).coeFn_toLp
    constructor
    · have hw : w ∈ N := N.starProjection_apply_mem u
      have h := (Submodule.mem_orthogonal' _ _).mp hw p
        (Submodule.subset_span (show p ∈ gradients D from ⟨φ,hφ,hpe⟩))
      rw [← h,L2.inner_def]
      exact integral_congr_ae (hpe.symm.mono fun _ h => congrArg (inner ℝ _) h)
    · have hrn : r ∈ N := orth hφ.lip r hre
      have h : ⟪u-w,r⟫ = 0 := Submodule.starProjection_inner_eq_zero _ _ hrn
      rw [inner_sub_left,sub_eq_zero] at h
      have ht : (∫ x in D, ⟪w x, rotJ (grad φ x)⟫) = ⟪w,r⟫ := by
        rw [L2.inner_def]
        exact integral_congr_ae (hre.symm.mono fun _ h => congrArg (inner ℝ _) h)
      rw [ht,← h,L2.inner_def,← neg_zero,← grad_curl hg hφ,← integral_neg]
      apply integral_congr_ae
      filter_upwards [hu.trans eg,hre] with x h₁ h₂
      rw [h₁,h₂,inner_coord,inner_coord,rotJ_apply0,rotJ_apply1,rotJ_apply0,rotJ_apply1]
      ring
  · have hm : ‖u-w‖ ≤ ‖u- -v‖ := by
      unfold w
      rw [Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, by rintro _ ⟨_,rfl⟩; exact norm_nonneg _⟩ (⟨-v,N.neg_mem vn⟩ : N)
    have hn : -v =ᵐ[volume.restrict D] fun x => -rotJ (rows f 1 x) := by
      filter_upwards [Lp.coeFn_neg v,hv] with x h h'
      rw [h,Pi.neg_apply,h']
    have h := pow_le_pow_left₀ (norm_nonneg _) hm 2
    rw [l2_diff u w hu EventuallyEq.rfl,l2_diff u (-v) hu hn] at h
    refine h.trans ?_
    rw [← integral_const_mul]
    apply integral_mono ((hr 0).sub (turn_lp (hr 1)).neg).norm.integrable_sq
      ((energy_integrable hb ho ⟨K,hf⟩).const_mul 4)
    intro x
    simp only [Pi.sub_apply,Pi.neg_apply,sub_neg_eq_add]
    exact defect_le _

end Orient.Rigid
