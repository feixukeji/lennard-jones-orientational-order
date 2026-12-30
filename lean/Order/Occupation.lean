import Order.Frames
import Order.Triangle
import Order.Star
import SunHu.DefFaces

/-! Compare the measure of the occupied part of the fundamental cell
with the ordered physical face sum. Only the lower bound for that sum
is needed, so overlaps of projected triangles need not be removed. -/
noncomputable section
open LJ LJ.Low LJ.Local MeasureTheory Set SunHu.Defect
open scoped ENNReal Classical Pointwise
namespace Orient.Faces

variable {p : Period} {ℓ q M : ℝ} {Y : Cloud}

lemma test_iff (b : SunHu.Powers) (hl : 0 < ℓ) (hp : p.L = M*ℓ) (hq : q ≤ 1/100)
    (dom : ∀ i ∈ Y, i.1 ∈ p.domain) (i : Y) :
    Good ℓ q (p.lift (points Y)).val i.val.1 ↔ Hex.test b M (coordinates p ℓ Y) i q := by
  rw [unit_star p.angle hl hq _ _ (root_mem dom i),unit_image hl hp dom]
  change HexS 1 q (range (Kernel.lift M (coordinates p ℓ Y))) (coordinates p ℓ Y i) ↔ _
  refine ⟨fun h => ?_,Hex.raw_test⟩
  have e := HexS.scale b.a_pos h
  rw [mul_one,← Set.range_comp] at e
  exact e

lemma charge_eq (b : SunHu.Powers) (hl : 0 < ℓ) (hp : p.L = M*ℓ) (hq : q ≤ 1/100)
    (dom : ∀ i ∈ Y, i.1 ∈ p.domain) :
    deviation p ℓ q Y + failed p ℓ q Y =
      ∑ i : Y, Hex.charge b M q (coordinates p ℓ Y) i := by
  let S := p.lift (points Y)
  unfold deviation failed
  rw [← Finset.sum_boole,← Finset.sum_add_distrib,← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := test_iff b hl hp hq dom i
  by_cases h : Good ℓ q S.val i.val.1
  · have u := (least_tolerance hl hq S i.val.1 h)
    let d := SunHu.delta ℓ q (S.shift (-i.val.1))
    have hd : d ≤ q := u.2 h
    have l : IsLeast {t : ℝ | 0 ≤ t ∧ Hex.test b M (coordinates p ℓ Y) i t} d := by
      refine ⟨⟨SunHu.delta_nn _ _ _, (test_iff b hl hp (hd.trans hq) dom i).mp u.1⟩,?_⟩
      intro v hv
      rcases le_total q v with a|a
      · exact hd.trans a
      exact u.2 ((test_iff b hl hp (a.trans hq) dom i).mpr hv.2)
    simp only [Hex.charge, Hex.error, S] at h u l ⊢
    rw [ite_eq_left h,ite_eq_right (not_not.mpr h),add_zero,ite_eq_left (e.mp h),
      u.csInf_eq,l.csInf_eq]
  · simp only [S] at h
    rw [Hex.charge,ite_eq_right h,ite_eq_left h,zero_add,ite_eq_right (mt e.mpr h)]

lemma piece_meas (p : Period) (ℓ M : ℝ) (t : Triple) : MeasurableSet (piece p ℓ M t) := by
  apply MeasurableSet.iUnion
  intro d
  exact ((Hex.triangle_closed (unitCoord p.angle ℓ (t.2.1 - t.1.1))
    (unitCoord p.angle ℓ (t.2.2 - t.1.1))).preimage
    (continuous_id'.sub (continuous_const (y := unitCoord p.angle ℓ t.1.1 + triPoint M d)))).measurableSet

lemma piece_bound (p : Period) (_hl : 0 < ℓ) (hm : 0 < M) (t : Triple) :
    (Kernel.area M).real (piece p ℓ M t) ≤ weight t / (Kernel.unitArea * ℓ^2) := by
  let x := unitCoord p.angle ℓ t.1.1
  let v := unitCoord p.angle ℓ (t.2.1-t.1.1)
  let w := unitCoord p.angle ℓ (t.2.2-t.1.1)
  let U := {z : Plane | Hex.Triangle v w (z-x)}
  have hU : volume U = ENNReal.ofReal (|Local.cross v w|/2) :=
    (measure_preimage_add_right volume (-x) {z | Hex.Triangle v w z}).trans (triangle_volume v w)
  let := Countable.of_equiv Kernel.Index (Kernel.site hm)
  have sum := (Kernel.fundamental hm).measure_eq_tsum U
  rw [← (Kernel.site hm).tsum_eq] at sum
  have e (i : Kernel.Index) : Kernel.site hm i +ᵥ U =
      {z : Plane | Hex.Triangle v w (z - (x + triPoint M i))} := by
    ext z
    constructor
    · rintro ⟨y,h,rfl⟩
      change Hex.Triangle v w (triPoint M i + y - (x + triPoint M i))
      rw [show triPoint M i + y - (x + triPoint M i) = y-x by abel]
      exact h
    · intro h
      refine ⟨z-triPoint M i,?_,?_⟩
      · change Hex.Triangle v w (z-triPoint M i-x)
        rw [show z-triPoint M i-x = z-(x+triPoint M i) by abel]
        exact h
      · change triPoint M i+(z-triPoint M i)=z
        abel
  simp_rw [e] at sum
  have h : volume.restrict (cell0 M) (piece p ℓ M t) ≤ volume U := by
    rw [piece,sum]
    apply (measure_iUnion_le _).trans
    apply ENNReal.tsum_le_tsum
    intro i
    rw [Measure.restrict_apply' (measurableSet_cell0 _)]
    exact le_rfl
  rw [hU] at h
  rw [measureReal_def, Kernel.area,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Kernel.unit_pos.le)]
  refine (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top h)
    (inv_nonneg.mpr Kernel.unit_pos.le)).trans_eq ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  unfold v w weight
  rw [unit_cross,abs_mul,abs_of_nonneg (sq_nonneg _)]
  ring

lemma occupied_le (b : SunHu.Powers) (hl : 0 < ℓ) (hp : p.L = M*ℓ)
    (hm : 2 < M) (hq : q ≤ 1/100) (dom : ∀ i ∈ Y, i.1 ∈ p.domain) :
    Kernel.J b M q (coordinates p ℓ Y) ≤ covered p ℓ q Y ∅ := by
  let X := coordinates p ℓ Y
  let F := Hex.failed b M q X
  let hM := zero_lt_two.trans hm
  let := Kernel.area_finite hM
  obtain ⟨R,hR⟩ := (Y.finite_toSet.image (fun i => ‖i.1‖ + 13/10*ℓ)).bddAbove
  have hr : ∀ i ∈ Y, ‖i.1‖ + 13/10*ℓ ≤ R :=
    fun i hi => hR (mem_image_of_mem _ hi)
  let T := list ℓ q (p.lift (points Y)) Y R
  have hq' : q ≤ 1/50 := by linarith
  have good (a : Atom Y) (ha : a.1 ∉ F) : Good ℓ q (p.lift (points Y)).val (phys p a) := by
    have h : Hex.test b M X a.1 q := by simpa [F,Hex.failed] using ha
    have ht := (test_iff b hl hp hq dom a.1).mpr h
    simpa [phys,p.shift_neg] using periodic_good ht (-a.2)
  have upper : 6 * Kernel.J b M q X ≤ ∑ t ∈ T, (Kernel.area M).real (piece p ℓ M t) := by
    apply measure_sixfold _ (Hex.occupied_measurable M q X F) _ _ (fun _ _ => piece_meas _ _ _ _)
    intro z hz
    obtain ⟨⟨⟨a,d,e⟩,h⟩,B,C,hB,hC,s,eq⟩ := mem_iUnion.mp hz
    have inj := Hex.labels_distinct hm hq' h
    have ma : a ∈ Hex.vertices (a,d,e) := by simp [Hex.vertices]
    have md : d ∈ Hex.vertices (a,d,e) := by simp [Hex.vertices]
    have me : e ∈ Hex.vertices (a,d,e) := by simp [Hex.vertices]
    obtain ⟨ga,gd,ge,ad,ae,de⟩ := h
    have h₁ := short_edge (a := a) (b := d) hl hp hq ad
    have h₂ := short_edge (a := a) (b := e) hl hp hq ae
    have h₃ := short_edge (a := d) (b := e) hl hp hq de
    exact six_pieces hl hp hr (good a ga) (good d gd) (good e ge) h₁ h₂ h₃
      (fun v => h₁.1 (congrArg (phys p) (inj ma md v).symm))
      (fun v => h₂.1 (congrArg (phys p) (inj ma me v).symm))
      (fun v => h₃.1 (congrArg (phys p) (inj md me v).symm)) hB hC s eq
  have le := upper.trans (Finset.sum_le_sum (fun t _ => piece_bound p hl hM t))
  rw [← Finset.sum_div] at le
  rw [covered_sum hr]
  change Kernel.J b M q X ≤ (∑ t ∈ T, weight t) / (6*Kernel.unitArea*ℓ^2)
  have := Kernel.unit_pos
  rw [le_div_iff₀ (by positivity)] at le ⊢
  linarith

end Orient.Faces
