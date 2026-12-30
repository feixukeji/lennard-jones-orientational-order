import Orient.Thin.Joint

/-! The image has the prescribed hard factor times the partition function
of the rejected particles. No logarithm of the hard factor is needed. -/
noncomputable section
open MeasureTheory Set Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin
variable (w : Window) (β μ η : ℝ) (p : Period)

def integrand (S T : Config) := ENNReal.ofReal
  (p.weight w.m w.n β μ (jn S T) / p.weight w.m w.n β μ S * score η p S T)

def part (S : Config) := ∫⁻ T, integrand w β μ η p S T ∂mQ p.domain

def correction (V : Config → ℝ) : Correction
  | none, X => V (points X)
  | some a, X => Real.log (part w β μ η a (points X)).toReal

lemma correction_bits (V : Config → ℝ) (q : Option Period) (X : Cloud) :
    correction w β μ η V q X = correction w β μ η V q (X.image fun a => (a.1,∅)) := by
  have e : points (X.image fun a => (a.1,∅)) = points X := by
    apply Config.ext'
    simp [points,image_image]
  cases q <;> simp only [correction,e]

lemma points_plain (S : Config) : points (plain S p) = p.base S := by
  apply Config.ext'
  change Prod.fst '' _ = p.central S
  simp [plain,image_image]

lemma integrand_meas (S : Config) : Measurable (integrand w β μ η p S) := by
  have h := p.measurable_weight (by linarith [w.hn] : 2 < w.n) w.hm β μ
  exact ((((h.comp (measurable_jn' S)).div_const _).mul
    (score_meas η p measurable_const measurable_id))).ennreal_ofReal

lemma part_ge_one (S : Config) : 1 ≤ part w β μ η p S := by
  have h := PerLim.vacuum_le (integrand_meas w β μ η p S) p.domain
  have he : sites p emp = ∅ := by ext x; rw [mem_sites]; simp [emp]
  have hp : 0 < p.weight w.m w.n β μ S := Real.exp_pos _
  simpa only [part,integrand,jn_emp,div_self hp.ne',one_mul,score,he,Finset.card_empty,add_zero,
    reject_empty,ENNReal.ofReal_one] using h

private lemma weight_same {S T : Config} (h : p.central S = p.central T) :
    p.weight w.m w.n β μ S = p.weight w.m w.n β μ T := by
  unfold Period.weight Period.energy
  rw [h]

lemma part_base (S : Config) : part w β μ η p (p.base S) = part w β μ η p S := by
  have he : p.central (p.base S) = p.central S := by
    change S.val ∩ p.domain ∩ p.domain = _
    rw [inter_assoc,inter_self]; rfl
  have es : sites p (p.base S) = sites p S := by
    ext x; exact (mem_sites.trans (show x ∈ p.central (p.base S) ↔ x ∈ p.central S by rw [he])).trans
      mem_sites.symm
  refine lintegral_congr fun T => ?_
  unfold integrand score
  rw [weight_same w β μ p he,weight_same w β μ p (S := jn (p.base S) T)
    (T := jn S T) (by rw [p.central_join,p.central_join,he]),es]

lemma mass_eq (S T : Config) : mass w β μ η p (S,T) =
    ENNReal.ofReal (p.weight w.m w.n β μ S * hard η p (sites p S)) *
      integrand w β μ η p S T := by
  have hs : 0 < p.weight w.m w.n β μ S := Real.exp_pos _
  have ht : 0 < p.weight w.m w.n β μ (jn S T) := Real.exp_pos _
  have hh := (hard_bounds η p (sites p S)).1
  change ENNReal.ofReal (p.weight w.m w.n β μ (jn S T)) *
    ENNReal.ofReal (hard η p (sites p S) * score η p S T) = _
  rw [integrand,← ENNReal.ofReal_mul ht.le,← ENNReal.ofReal_mul (mul_nonneg hs.le hh)]
  congr 1; field_simp

def density (S : Config) := ∫⁻ T, mass w β μ η p (S,T) ∂mQ p.domain

lemma density_eq (S : Config) : density w β μ η p S =
    ENNReal.ofReal (p.weight w.m w.n β μ S * hard η p (sites p S)) * part w β μ η p S := by
  simp only [density,mass_eq,part,lintegral_const_mul _ (integrand_meas w β μ η p S)]

lemma joint_total : joint w β μ η p univ = p.raw w.m w.n β μ univ := by
  rw [← joint_fst w β μ η p,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]

lemma total_mass : (∫⁻ S, density w β μ η p S ∂mQ p.domain) = joint w β μ η p univ := by
  rw [joint,Measure.map_apply output_meas MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_prod _ (mass_meas _ _ _ _ _).aemeasurable]
  rfl

lemma density_formula (V : Config → ℝ) (S : Config) (h : density w β μ η p S ≠ ⊤) :
    density w β μ η p S = ENNReal.ofReal (p.weight w.m w.n β μ S *
      Real.exp (correction w β μ η V (some p) (plain S p)) * hardFactor η p (plain S p)) := by
  rw [correction,points_plain,part_base,hard_plain,density_eq]
  rw [density_eq] at h
  by_cases hz : hard η p (sites p S) = 0
  · simp [hz]
  have hh := lt_of_le_of_ne (hard_bounds η p (sites p S)).1 (Ne.symm hz)
  have hp : 0 < p.weight w.m w.n β μ S * hard η p (sites p S) := mul_pos (Real.exp_pos _) hh
  have ht : part w β μ η p S ≠ ⊤ := by
    intro he
    exact h (he ▸ ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne')
  have h0 := (one_pos.trans_le (part_ge_one w β μ η p S)).ne'
  rw [Real.exp_log (ENNReal.toReal_pos h0 ht),mul_right_comm,
    ENNReal.ofReal_mul hp.le,ENNReal.ofReal_toReal ht]

theorem joint_snd (V : Config → ℝ) (hp : 4 < p.L) (hb : 0 < β) :
    (joint w β μ η p).map Prod.snd = thinned w β μ η p (correction w β μ η V) := by
  have hfin : (∫⁻ S, density w β μ η p S ∂mQ p.domain) ≠ ⊤ := by
    rw [total_mass,joint_total]
    exact p.raw_finite hp (by linarith [w.hn]) w.hm hb μ
  have hd : Measurable (density w β μ η p) := (mass_meas w β μ η p).lintegral_prod_right'
  ext B hB
  rw [Measure.map_apply measurable_snd hB,joint,
    Measure.map_apply output_meas (measurable_snd hB),withDensity_apply _
      (output_meas (measurable_snd hB)),thinned,withDensity_apply _ hB]
  have e : output ⁻¹' (Prod.snd ⁻¹' B) = B ×ˢ (univ : Set Config) := by ext z; simp [output]
  rw [e,← Measure.prod_restrict,Measure.restrict_univ,
    lintegral_prod _ (mass_meas _ _ _ _ _).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_lt_top hd hfin)] with S hS
  exact density_formula w β μ η p V S hS.ne

end Orient.Thin
