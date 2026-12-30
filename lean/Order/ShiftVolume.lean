import Orient.Evo.Period

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Rec

def labelCell (p : Period) (ι : Type) := univ.pi (fun _ : ι => p.domain)

theorem shift_volume (p : Period) {ι : Type} [Fintype ι]
    (F : (ι → Plane) → ℝ≥0∞) (m : Measurable F) :
    (∫⁻ x in labelCell p ι, ∑' v : ι → Lattice, F (fun i => x i + p.shift (v i))) ≤
      ∫⁻ z, F z := by
  let shift (v : ι → Lattice) := fun i => p.shift (v i)
  let cell (v : ι → Lattice) := (fun x => x + shift v) '' labelCell p ι
  have hm : MeasurableSet (labelCell p ι) := MeasurableSet.univ_pi fun _ => p.domain_measurable
  have meas (v) : MeasurableSet (cell v) :=
    (measurableEmbedding_addRight (shift v)).measurableSet_image' hm
  have inside {v z} (hz : z ∈ cell v) (i : ι) : z i - p.shift (v i) ∈ p.domain := by
    obtain ⟨x,hx,rfl⟩ := hz
    change x i + p.shift (v i) - p.shift (v i) ∈ p.domain
    rw [add_sub_cancel_right]
    exact hx i (mem_univ _)
  have dis : Pairwise (Function.onFun Disjoint cell) := by
    intro u v ne
    refine disjoint_left.mpr fun z hu hv => ne (funext fun i => ?_)
    exact ((p.mem_shift_iff _ _).mp (inside hu i)).trans
      ((p.mem_shift_iff _ _).mp (inside hv i)).symm
  have mp (v) := measurePreserving_add_right (volume : Measure (ι → Plane)) (shift v)
  change (∫⁻ x in labelCell p ι, ∑' v, F (x + shift v)) ≤ _
  rw [lintegral_tsum (f := fun v x => F (x + shift v))
    (fun v => (m.comp (mp v).measurable).aemeasurable)]
  refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (⋃ v, cell v) F)
  rw [lintegral_iUnion meas dis]
  exact tsum_congr fun v => (mp v).setLIntegral_comp_emb
    (measurableEmbedding_addRight (shift v)) F (labelCell p ι)

end Orient.Rec
