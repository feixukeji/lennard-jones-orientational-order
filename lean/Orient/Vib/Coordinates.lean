import Orient.Vib.Fixed

/-! Changing coordinates for the conditional input, without assuming
absolute continuity of the distribution of the pins. -/
noncomputable section
open LJ Filter Topology MeasureTheory Set
open scoped ENNReal
namespace Orient.Vib

variable {b : Record} {Q : Measure b.Space} {H : ℝ}

lemma map_density {F G : b.Space → b.Space} (mf : Measurable F) (mg : Measurable G)
    (inv : Function.LeftInverse G F) {c : ℝ} (hc : 0 < c)
    (scale : (volume : Measure b.Space).map F = ENNReal.ofReal c • volume)
    {f : b.Space → ℝ} (h : Measurable f)
    (e : Q = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    Q.map F = volume.withDensity (fun y => ENNReal.ofReal (c*f (G y))) := by
  let p := fun y => ENNReal.ofReal (f (G y))
  have a : Q.map F = ((volume : Measure b.Space).map F).withDensity p := by
    ext S hs
    rw [e,Measure.map_apply mf hs,withDensity_apply _ (mf hs),withDensity_apply _ hs,
      setLIntegral_map hs (show Measurable p from (h.comp mg).ennreal_ofReal) mf]
    simp only [p,inv _]
  have eq : (fun y => ENNReal.ofReal (c*f (G y))) = ENNReal.ofReal c • p := by
    funext y; exact ENNReal.ofReal_mul hc.le
  rw [a,scale,withDensity_smul_measure,eq,withDensity_smul' _ _ ENNReal.ofReal_ne_top]

lemma map_entropy [IsProbabilityMeasure Q] {F G : b.Space → b.Space}
    (mf : Measurable F) (mg : Measurable G) (inv : Function.LeftInverse G F)
    {c : ℝ} (hc : 0 < c)
    (scale : (volume : Measure b.Space).map F = ENNReal.ofReal c • volume)
    (ent : Entropy (b := b) Q H) :
    Entropy (b := b) (Q.map F) (H-Real.log c) := by
  obtain ⟨f,meas,nn,e,hi,rfl⟩ := ent
  let g := fun y => c*f (G y)
  have m : Measurable g := measurable_const.mul (meas.comp mg)
  have a : ∀ᵐ x ∂Q, 0 < f x := by
    rw [e,ae_withDensity_iff meas.ennreal_ofReal]
    exact .of_forall fun x h => (nn x).lt_of_ne fun he => h (by rw [← he]; simp)
  have eq : (fun x => Real.log (g (F x))) =ᵐ[Q] fun x => Real.log c+Real.log (f x) := by
    filter_upwards [a] with x hx
    simp only [g,inv x,Real.log_mul hc.ne' hx.ne']
  refine ⟨g,m,fun y => mul_nonneg hc.le (nn _),map_density mf mg inv hc scale meas e,?_,?_⟩
  · exact (integrable_map_measure m.log.aestronglyMeasurable mf.aemeasurable).mpr
      (((integrable_const _).add hi).congr eq.symm)
  rw [integral_map mf.aemeasurable m.log.aestronglyMeasurable,integral_congr_ae eq,
    integral_add (integrable_const _) hi]
  simp; ring

abbrev Frames (b : Record) := Fin b.free → Plane ≃ₗᵢ[ℝ] Plane

def rotateSites (b : Record) (A : Frames b) : b.Space →L[ℝ] b.Space :=
  ContinuousLinearMap.pi fun i =>
    (A i).toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)

lemma rotate_preserves (b : Record) (A : Frames b) :
    MeasurePreserving (rotateSites b A) volume volume :=
  volume_preserving_pi (α' := fun _ : Fin b.free => Plane) (β' := fun _ => Plane)
    (f := fun i => A i) fun i => (A i).measurePreserving

def centered (b : Record) (A : Frames b) (β : ℝ) (y : b.Space) (x : b.Space) : b.Space :=
  Real.sqrt β • rotateSites b A (x-y)

lemma centered_meas (b : Record) (A : Frames b) (β : ℝ) (y : b.Space) :
    Measurable (centered b A β y) := by unfold centered; fun_prop

lemma centered_vol (b : Record) (A : Frames b) {β : ℝ} (hβ : 0 < β) (y : b.Space) :
    (volume : Measure b.Space).map (centered b A β y) = ENNReal.ofReal ((β^b.free)⁻¹) • volume := by
  let F := fun x : b.Space => rotateSites b A (x + -y)
  have h : MeasurePreserving F volume volume :=
    (rotate_preserves b A).comp (measurePreserving_add_right volume (-y))
  have d : Module.finrank ℝ b.Space = 2*b.free := by
    simp [Record.Space,Plane,Module.finrank_pi_fintype,mul_comm]
  have e : centered b A β y = (fun x : b.Space => Real.sqrt β • x) ∘ F := by
    funext x; simp only [centered,Function.comp_apply,F,sub_eq_add_neg]
  rw [e,← Measure.map_map (by fun_prop) h.measurable,h.map_eq,
    Measure.map_addHaar_smul volume (Real.sqrt_pos.mpr hβ).ne',d,pow_mul,Real.sq_sqrt hβ.le,
    abs_of_pos (by positivity)]

theorem centered_entropy [IsProbabilityMeasure Q] (ent : Entropy (b := b) Q H)
    (A : Frames b) {β : ℝ} (hβ : 0 < β) (y : b.Space) :
    Entropy (b := b) (Q.map (centered b A β y)) (H+b.free*Real.log β) := by
  let G := fun u : b.Space => (Real.sqrt β)⁻¹ •
    rotateSites b (fun i => (A i).symm) u+y
  have left : Function.LeftInverse G (centered b A β y) := by
    intro x
    ext1 i
    change (Real.sqrt β)⁻¹ • (A i).symm (Real.sqrt β • A i (x i-y i))+y i = x i
    rw [map_smul,LinearIsometryEquiv.symm_apply_apply,inv_smul_smul₀
      (Real.sqrt_pos.mpr hβ).ne',sub_add_cancel]
  have w := map_entropy (centered_meas b A β y) (show Measurable G by unfold G; fun_prop)
    left (by positivity) (centered_vol b A hβ y) ent
  simpa only [Real.log_inv,Real.log_pow,sub_neg_eq_add] using w

theorem centered_mean [IsProbabilityMeasure Q] (hi : Integrable id Q) (A : Frames b) (β : ℝ) :
    let y := ∫ x, x ∂Q
    ∫ u, u ∂Q.map (centered b A β y) = 0 := by
  intro y
  rw [integral_map (centered_meas b A β y).aemeasurable
    (f := fun u => u) measurable_id.aestronglyMeasurable]
  unfold centered
  have i : Integrable (fun x => x-y) Q := hi.sub (integrable_const _)
  rw [integral_smul,(rotateSites b A).integral_comp_comm i,integral_sub
    (show Integrable (fun x => x) Q from hi) (integrable_const _)]
  simp [y]

lemma piece_bounded {r : Run} {B : Book} {γ : ℝ} {p : Period} {j : ℕ}
    (enc : Encoding r j B) (hγ : 0 < γ) (hγ' : γ < 1)
    (hb : b.lift ∈ B.piece r γ j p b) (hQ : OnPiece B r γ j p b Q) :
    ∃ C : ℝ, ∀ᵐ x ∂Q, ‖x‖ ≤ C := by
  obtain ⟨X,hX,e⟩ := hb
  change B.encode γ j p X = b at e
  have w := (enc γ hγ hγ' p).2 X hX
  rw [e] at w
  let k : Fin b.fixed := ⟨0,w.2.1⟩
  let g := fun i => |r.a.ε| * ‖b.lift i-b.pin k+p.shift 0‖
  let C := ∑ i, g i
  have nn (i) : 0 ≤ g i := by unfold g; positivity
  have cp : 0 ≤ C := Finset.sum_nonneg fun i _ => nn i
  refine ⟨C+‖b.lift‖,?_⟩
  filter_upwards [hQ.2.2] with x hx
  have rel := w.2.2.2.2.2.2.2.2.1 x hx
  have h : ‖x-b.lift‖ ≤ C := by
    apply (pi_norm_le_iff_of_nonneg cp).mpr
    intro i
    have u := rel (.inr i) (.inl k) 0
    simp only [Record.pos,Sum.elim_inr,Sum.elim_inl,sub_self,sub_zero] at u
    exact (u.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))).trans
      (Finset.single_le_sum (f := g) (fun j _ => nn j) (Finset.mem_univ _))
  exact (norm_le_norm_sub_add x b.lift).trans (by linarith)

theorem centered_second {r : Run} {B : Book} {γ : ℝ} {p : Period} {j : ℕ}
    (enc : Encoding r j B) (hγ : 0 < γ) (hγ' : γ < 1)
    (hb : b.lift ∈ B.piece r γ j p b) (hQ : OnPiece B r γ j p b Q)
    (A : Frames b) (β : ℝ) (y : b.Space) :
    MemLp id 2 (Q.map (centered b A β y)) := by
  obtain ⟨C,hC⟩ := piece_bounded enc hγ hγ' hb hQ
  have := hQ.1
  have m : MemLp id 2 Q := MemLp.of_bound measurable_id.aestronglyMeasurable C hC
  rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (centered_meas b A β y).aemeasurable]
  have w := (rotateSites b A).lipschitzWith.comp_memLp (map_zero _)
    (m.sub (memLp_const y))
  exact w.const_smul (Real.sqrt β)

end Orient.Vib
