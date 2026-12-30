import Orient.Evo.Dyn.Push

noncomputable section
open MeasureTheory Set LJ LJ.Local
open scoped Classical ENNReal
namespace Orient.Evo.Dyn

theorem weighted_ofReal {p : Period} {d : ℝ} {w : ℝ≥0∞} {g : Plane → ℝ≥0∞}
    (top : w ≠ ⊤) (bound : ∃ b, ∀ z ∈ p.domain, g z ≤ ENNReal.ofReal b)
    (meas : Measurable fun z => w * g z) (dpos : 0 < d) :
    (∫⁻ z in p.domain, w * g z) =
      ENNReal.ofReal d * (w * ENNReal.ofReal ((∫ z in p.domain, (g z).toReal) / d)) := by
  by_cases hw : w = 0
  · simp [hw]
  have mg : Measurable g := by
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hw top, one_mul] using meas.const_mul w⁻¹
  obtain ⟨b, hb⟩ := bound
  have int : IntegrableOn (fun z => (g z).toReal) p.domain := by
    refine IntegrableOn.of_bound p.domain_lt_top mg.ennreal_toReal.aestronglyMeasurable
      (ENNReal.ofReal b).toReal ?_
    filter_upwards [ae_restrict_mem p.domain_measurable] with z hz
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb z hz)
  rw [lintegral_const_mul' w _ top, mul_left_comm (ENNReal.ofReal d),
    ← ENNReal.ofReal_mul dpos.le, mul_div_cancel₀ _ dpos.ne',
    ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => ENNReal.toReal_nonneg)]
  refine congrArg (w * ·) (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem p.domain_measurable] with z hz
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb z hz))).symm

theorem receiving_rate {r : Run} {j : ℕ} {p : Period} (h : Stage r j p)
    (inf : r.Inflow j) (hc : Central r j p) (hr : 0 < r.a.R j) {t : ℝ} (ht : t ∈ unitTime)
    {X : Cloud} (ok : r.sectorOK j p X) {w : ℝ≥0∞} (top : w ≠ ⊤)
    (meas : Measurable fun z => w * r.incoming j p z t X [] (r.flow j t)) :
    (∫⁻ z in p.domain, w * r.incoming j p z t X [] (r.flow j t)) =
      ENNReal.ofReal ((r.a.R j:ℝ)^2) * (w * arriving r j p t X) := by
  have hp : r.a.radius j ≤ p.L := h.s.minL (j+1) le_rfl
  have flow (Y) (hy : r.sectorOK j p Y) :
      r.flow j t p Y - r.U j p Y ≤ jumpBound r j p :=
    ((h.prop.2.2.2.2 t ht).2.1 p hp Y hy).1.2
  rw [arriving, masked, ite_eq_left ok]
  refine weighted_ofReal top ?_ meas (by positivity)
  exact ⟨_, fun z hz => incoming_bound hc inf hp ok ht hz flow⟩

end Orient.Evo.Dyn
