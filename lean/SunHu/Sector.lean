import SunHu.Derivative

/-! Changes of variables on every finite sector of the DLR
specification. Both exceptional circles and their images are null. -/
open LJ LJ.Local MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal
noncomputable section
namespace SunHu.Cutoff

variable {r : ℝ} {n k : ℕ} {v : Plane}
def tuple (r : ℝ) (n : ℕ) (v : Plane) (x : Fin k → Plane) := move r n v ∘ x
def tangent (r : ℝ) (n : ℕ) (v : Plane) (x : Fin k → Plane) :=
  ContinuousLinearMap.pi (fun i => (fderiv ℝ (move r n v) (x i)).comp
    (ContinuousLinearMap.proj (φ:=fun _ : Fin k => Plane) i))

def smooth (r : ℝ) (n k : ℕ) :=
  {x : Fin k → Plane | ∀ i, ‖x i‖ ≠ r ∧ ‖x i‖ ≠ radius r n}

theorem smooth_meas (r : ℝ) (n k : ℕ) : MeasurableSet (smooth r n k) := by
  unfold smooth
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    ((measurableSet_eq_fun (measurable_pi_apply i).norm measurable_const).compl.inter
      (measurableSet_eq_fun (measurable_pi_apply i).norm measurable_const).compl)

theorem tuple_deriv (hr : 0 < r) (hn : 0 < n) (v : Plane) {x : Fin k → Plane}
    (e : x ∈ smooth r n k) :
    HasFDerivAt (tuple r n v) (tangent r n v x) x ∧
      (tangent r n v x).det = ∏ i, (1+slope r n v (x i)) := by
  have a (i) := move_deriv hr hn v (e i).1 (e i).2
  constructor
  · exact hasFDerivAt_pi.mpr (fun i => (a i).1.comp x (hasFDerivAt_apply i x))
  · exact (LinearMap.det_pi (fun i => (fderiv ℝ (move r n v) (x i)).toLinearMap)).trans
      (Finset.prod_congr rfl (fun i _ => (a i).2))

theorem away (k : ℕ) (v : Plane) (r : ℝ) :
    ∀ᵐ x : Fin k → Plane, ∀ i, ‖x i - v‖ ≠ r := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff,volume_pi]
  have a := Measure.pi_eval_preimage_null (i:=i) (fun _ : Fin k => (volume : Measure Plane))
    (volume.addHaar_sphere v r)
  simpa only [not_not,←dist_eq_norm,Function.eval,preimage,sphere,mem_ofPred_eq] using a

theorem outside_fixed (hr : 0 < r) (hn : 0 < n) (v : Plane)
    {D : Set Plane} (big : closedBall 0 (radius r n) ⊆ D) {x : Plane} (h : x ∉ D) :
    move r n v x = x := by
  rw [move,outer hr hn (le_of_not_ge (fun e => h (big (mem_closedBall_zero_iff.mpr e)))),
    zero_smul,add_zero]

theorem stays (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n)
    {D : Set Plane} (big : closedBall 0 (radius r n) ⊆ D) (x : Plane) :
    move r n v x ∈ D ↔ x ∈ D := by
  constructor
  · intro a
    by_contra b
    rw [outside_fixed hr hn v big b] at a
    exact b a
  · intro a
    by_contra b
    have e := (bijective hr hn s).1 (outside_fixed hr hn v big b)
    exact b (e.symm ▸ a)

theorem change_sector (hr : 0 < r) (hn : 0 < n) (s : 2*‖v‖ ≤ r*den n)
    {D : Set Plane} (m : MeasurableSet D) (big : closedBall 0 (radius r n) ⊆ D)
    (f : (Fin k → Plane) → ℝ≥0∞) :
    (∫⁻ x in univ.pi (fun _ => D), f x) =
      ∫⁻ x in univ.pi (fun _ => D),
        ENNReal.ofReal |∏ i, (1+slope r n v (x i))| * f (tuple r n v x) := by
  let Q := univ.pi (fun _ : Fin k => D)
  let W := Q ∩ smooth r n k
  have mw : MeasurableSet W := (MeasurableSet.univ_pi (fun _ => m)).inter (smooth_meas _ _ _)
  have eq : W =ᵐ[volume] Q := by
    filter_upwards [away k 0 r,away k 0 (radius r n)] with x a b
    have t : x ∈ smooth r n k := fun i => ⟨by simpa using a i,by simpa using b i⟩
    exact propext (and_iff_left t)
  have im : tuple r n v '' W =ᵐ[volume] Q := by
    filter_upwards [away k v r,away k 0 (radius r n)] with y a b
    apply propext
    constructor
    · rintro ⟨x,⟨hx,_⟩,rfl⟩ i _
      exact (stays hr hn s big _).mpr (hx i (mem_univ _))
    · intro yq
      choose x hx using fun i => (bijective hr hn s).2 (y i)
      refine ⟨x,⟨fun i _ => (stays hr hn s big _).mp (by rw [hx]; exact yq _ (mem_univ _)),?_⟩,
        funext hx⟩
      intro i
      constructor
      · intro z
        apply a i
        rw [←hx,move,inner hr hn z.le,one_smul,add_sub_cancel_right,z]
      · intro z
        apply b i
        rw [←hx,move,outer hr hn z.ge,zero_smul,add_zero,sub_zero,z]
  have inj : InjOn (tuple r n v) W :=
    fun _ _ _ _ e => funext fun i => (bijective hr hn s).1 (congrFun e i)
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume mw
    (f':=tangent r n v) (fun _ hx => (tuple_deriv hr hn v hx.2).1.hasFDerivWithinAt) inj f
  rw [Measure.restrict_congr_set im] at h
  apply h.trans
  rw [←Measure.restrict_congr_set eq]
  apply setLIntegral_congr_fun mw
  intro x hx
  simp only [(tuple_deriv hr hn v hx.2).2]

end SunHu.Cutoff

