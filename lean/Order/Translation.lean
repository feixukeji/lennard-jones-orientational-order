import Orient.PerLim
import LJLow.GinA

/-! Averaging in space commutes with expectation for the unmodified gas. -/
noncomputable section
open MeasureTheory Filter LJ LJ.Local
namespace Orient

lemma lift_idem (p : Period) (X : Config) : p.lift (p.lift X) = p.lift X := by
  apply Config.ext'
  ext x
  rw [p.mem_lift,p.mem_lift,p.fold_id (p.fold_mem _),p.mem_lift]

lemma average_first {E : Type} [MeasurableSpace E] {J : Measure (Config × E)}
    [IsProbabilityMeasure J] {p : Period} {m n β μ : ℝ}
    (st : Stationary (p.gas m n β μ)) (law : J.map Prod.fst = p.gas m n β μ)
    (U : Measure Plane) [IsProbabilityMeasure U] {f : Config → ℝ}
    (mf : Measurable f) (fi : Integrable f (p.gas m n β μ)) :
    Integrable (fun a => ∫ z, f ((p.lift a.1).shift z) ∂U) J ∧
      (∫ a, ∫ z, f ((p.lift a.1).shift z) ∂U ∂J) = ∫ S, f S ∂p.gas m n β μ := by
  let V := p.gas m n β μ
  let X (z : Plane) (a : Config × E) := (p.lift a.1).shift z
  have mx (z : Plane) : Measurable (X z) :=
    (Config.measurable_shift' _).comp (p.measurable_lift.comp measurable_fst)
  have pv (z : Plane) : J.map (X z) = V := by
    change J.map ((Config.shift z) ∘ p.lift ∘ Prod.fst) = _
    have e : V.map p.lift = V := by
      unfold V Period.gas
      rw [Measure.map_map p.measurable_lift p.measurable_lift,
        show p.lift ∘ p.lift = p.lift from funext (lift_idem p)]
    rw [← Measure.map_map (Config.measurable_shift' _) (p.measurable_lift.comp measurable_fst),
      ← Measure.map_map p.measurable_lift measurable_fst,law]
    change (V.map p.lift).map _ = V
    rw [e]
    exact st.shift _
  have avg (g : Config → ℝ) (hg : Measurable g) (z : Plane) :
      (∫ a, g (X z a) ∂J) = ∫ S, g S ∂V := by
    rw [← integral_map (mx z).aemeasurable hg.aestronglyMeasurable,pv]
  let h := fun a : (Config × E) × Plane => f (X a.2 a.1)
  have mh : Measurable h := mf.comp (Config.measurable_shift.comp
    ((p.measurable_lift.comp measurable_fst.fst).prodMk measurable_snd))
  have hi : Integrable h (J.prod U) := by
    refine (integrable_prod_iff' mh.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z => ?_,?_⟩
    · exact (show MeasurePreserving (X z) J V from
        ⟨mx _,pv _⟩).integrable_comp_of_integrable fi
    · suffices (fun z => ∫ a, ‖h (a,z)‖ ∂J) = fun _ => ∫ S, ‖f S‖ ∂V by
        rw [this]
        exact integrable_const _
      exact funext (avg (fun S => ‖f S‖) mf.norm)
  refine ⟨hi.integral_prod_left,?_⟩
  calc
    _ = ∫ a, h a ∂J.prod U := (integral_prod h hi).symm
    _ = ∫ _z, (∫ S, f S ∂V) ∂U := (integral_prod_symm h hi).trans
      (integral_congr_ae (ae_of_all _ (avg f mf)))
    _ = _ := by simp [V]

end Orient
