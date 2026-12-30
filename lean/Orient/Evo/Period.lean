import Orient.PerLim.Domain
import Orient.Design.Boundary

/-! Central representatives, including points on the seams of the half-open period. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Period

variable (p : Period)

lemma domain_measurable : MeasurableSet p.domain := by
  rw [domain_eq]
  exact (rotP p.angle).symm.continuous.measurable (measurableSet_fdom _)

lemma domain_volume : volume p.domain = ENNReal.ofReal p.area := by
  rw [domain_eq,(rotP p.angle).symm.measurePreserving.measure_preimage
    (measurableSet_fdom _).nullMeasurableSet,volume_fdom_eq p.pos]
  rfl

lemma domain_real : volume.real p.domain = p.area := by
  rw [measureReal_def,domain_volume,ENNReal.toReal_ofReal p.area_pos.le]

lemma domain_lt_top : volume p.domain < ⊤ := p.domain_volume ▸ ENNReal.ofReal_lt_top

lemma mem_shift_iff (x : Plane) (v : Lattice) :
    x - p.shift v ∈ p.domain ↔
      let y := (rotP p.angle).symm x
      v = (⌊(y 0 - y 1/Real.sqrt 3)/p.L⌋,⌊y 1/(Real.sqrt 3/2*p.L)⌋) := by
  rw [domain_eq,mem_preimage,shift,map_sub,LinearIsometryEquiv.symm_apply_apply]
  exact mem_fdom_iff p.pos _ _

lemma wrap_spec (x : Plane) : p.wrap x ∈ p.domain ∧ ∃ v, x = p.wrap x + p.shift v := by
  have ex : ∃ y ∈ p.domain, ∃ v, x = y + p.shift v := by
    let y := (rotP p.angle).symm x
    let v := (⌊(y 0 - y 1/Real.sqrt 3)/p.L⌋,⌊y 1/(Real.sqrt 3/2*p.L)⌋)
    exact ⟨x - p.shift v,(p.mem_shift_iff _ _).mpr rfl,v,(sub_add_cancel _ _).symm⟩
  simp only [wrap,ex,↓reduceDIte]
  exact ex.choose_spec

lemma wrap_of_mem {x : Plane} (hx : x ∈ p.domain) : p.wrap x = x := by
  obtain ⟨hm,v,hv⟩ := p.wrap_spec x
  have h : x - p.shift v ∈ p.domain := by rwa [eq_sub_iff_add_eq.mpr hv.symm |>.symm]
  have h₀ : x - p.shift 0 ∈ p.domain := by rwa [shift_zero,sub_zero]
  have e := ((p.mem_shift_iff _ _).mp h).trans ((p.mem_shift_iff _ _).mp h₀).symm
  simpa only [e,shift_zero,add_zero] using hv.symm

lemma sep_le (x y : Plane) (v : Lattice) : sepDist p x y ≤ ‖x-y+p.shift v‖ :=
  ciInf_le ⟨0,forall_mem_range.mpr fun _ => norm_nonneg _⟩ _

lemma separated_proj {η : ℝ} (hη : 0 ≤ η) {X : Cloud} (h : separated p η X) :
    InjOn Prod.fst (X : Set (Plane × Bits)) := by
  intro a ha b hb e
  by_contra ne
  have l := (hη.trans_lt (h a ha b hb ne)).trans_le (p.sep_le _ _ 0)
  simp [e,shift_zero] at l

lemma move_id {X : Cloud} (h : ∀ x ∈ X, x.1 ∈ p.domain) : Run.move p id X = X := by
  unfold Run.move
  apply Eq.trans _ (Finset.image_id (s := X))
  exact Finset.image_congr fun x hx => Prod.ext (p.wrap_of_mem (h x hx)) rfl

end Orient.Period
