import Order.Occupation
import Orient.Evo.Period

noncomputable section
open LJ MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Faces

theorem triangle_mass (p : Period) {ι : Type} (I : Finset ι) (T : ι → Set Plane)
    (meas : ∀ i, MeasurableSet (T i))
    (multi : ∀ x : Plane, ∀ S : Finset (ι × Lattice),
      (∀ j ∈ S, j.1 ∈ I ∧ x - p.shift j.2 ∈ T j.1) → S.card ≤ 6) :
    ∑ i ∈ I, volume.real (T i) ≤ 6*p.area := by
  let A (j : ι × Lattice) := (fun x => x - p.shift j.2) ⁻¹' T j.1
  have mA (j) : MeasurableSet (A j) := (measurable_id.sub_const _) (meas j.1)
  let μ := (volume : Measure Plane).restrict p.domain
  have cover (i : ι) : volume (T i) ≤ ∑' v : Lattice, μ (A (i,v)) := by
    let U (v : Lattice) := (fun x => x + p.shift v) ⁻¹' (A (i,v) ∩ p.domain)
    have sub : T i ⊆ ⋃ v, U v := by
      intro x hx
      refine mem_iUnion.mpr ⟨-p.index x,?_,?_⟩
      · change x + p.shift (-p.index x) - p.shift (-p.index x) ∈ T i
        rwa [add_sub_cancel_right]
      change x + p.shift (-p.index x) ∈ p.domain
      rw [p.shift_neg,← sub_eq_add_neg]
      exact p.fold_mem x
    refine (measure_mono sub).trans ((measure_iUnion_le U).trans_eq (tsum_congr fun v => ?_))
    rw [show volume (U v) = volume (A (i,v) ∩ p.domain) from
      measure_preimage_add_right volume (p.shift v) _,Measure.restrict_apply (mA _)]
  have finite (V : Finset Lattice) : (∑ j ∈ I ×ˢ V, μ (A j)) ≤ 6*volume p.domain := by
    let f (j : ι × Lattice) := (A j).indicator (fun _ => (1:ℝ≥0∞))
    have mf (j) : Measurable (f j) := measurable_const.indicator (mA j)
    have point (x : Plane) : (∑ j ∈ I ×ˢ V, f j x) ≤ 6 := by
      let S := (I ×ˢ V).filter fun j => x ∈ A j
      have count : S.card ≤ 6 := multi x S fun j hj =>
        ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hj).1).1,(Finset.mem_filter.mp hj).2⟩
      simp only [f,Set.indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast count
    have mass (j) : μ (A j) = ∫⁻ x, f j x ∂μ := (lintegral_indicator_one (mA j)).symm
    rw [Finset.sum_congr rfl (fun j _ => mass j),← lintegral_finsetSum _ (fun j _ => mf j)]
    exact (lintegral_mono point).trans_eq (setLIntegral_const p.domain 6)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) p.area_pos.le)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,← p.domain_volume]
  refine (Finset.sum_le_sum fun i _ => ENNReal.ofReal_toReal_le.trans (cover i)).trans ?_
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable,ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun V => ?_
  rw [Finset.sum_comm]
  simpa only [Finset.sum_product] using finite V

end Orient.Faces
