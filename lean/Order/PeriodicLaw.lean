import Orient.PerLim

open LJ LJ.Local LJ.Exp MeasureTheory Set
open scoped ENNReal
namespace Orient.Period

/-! §9.1. Translate the points of the central period and fold them back.
On each piece of the domain this map is an ordinary translation. -/

private lemma preserving_fold_translate (p : Period) (z : Plane) :
    MeasurePreserving (fun x => p.fold (x + z))
      (volume.restrict p.domain) (volume.restrict p.domain) := by
  have hf : Measurable fun x => p.fold (x + z) := p.measurable_fold.comp (measurable_id.add_const z)
  refine ⟨hf, ?_⟩
  ext A hA
  rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA), Measure.restrict_apply hA]
  let U := fun v => {x | x + z - p.shift v ∈ A ∩ p.domain ∧ x ∈ p.domain}
  let V := fun v => {y | y ∈ A ∩ p.domain ∧ y - z + p.shift v ∈ p.domain}
  have mU (v) : MeasurableSet (U v) :=
    (((measurable_id.add_const z).sub_const _) (hA.inter p.measurable_domain)).inter
      p.measurable_domain
  have mV (v) : MeasurableSet (V v) :=
    (hA.inter p.measurable_domain).inter
      (((measurable_id.sub_const z).add_const _) p.measurable_domain)
  have dU : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (((p.mem_domain_iff (x + z) _).mp hi.1.2).trans
      ((p.mem_domain_iff (x + z) _).mp hj.1.2).symm)
  have dV : Pairwise (Function.onFun Disjoint V) := by
    intro i j hij
    exact disjoint_left.mpr fun y hi hj =>
      hij (p.unique hj.2 hi.2 (v := i) (w := j) (add_right_comm _ _ _)).2
  have eU : (fun x => p.fold (x + z)) ⁻¹' A ∩ p.domain = ⋃ v, U v := by
    ext x
    rw [mem_iUnion]
    constructor
    · exact fun hx => ⟨p.index (x + z), ⟨hx.1, p.fold_mem _⟩, hx.2⟩
    · rintro ⟨v, hv⟩
      obtain rfl := (p.mem_domain_iff (x + z) v).mp hv.1.2
      exact ⟨hv.1.1, hv.2⟩
  have eV : A ∩ p.domain = ⋃ v, V v := by
    ext y
    rw [mem_iUnion]
    refine ⟨fun hy => ⟨-p.index (y - z), hy, ?_⟩, fun ⟨_, h⟩ => h.1⟩
    rw [p.shift_neg, ← sub_eq_add_neg]
    exact p.fold_mem _
  rw [eU, eV, measure_iUnion dU mU, measure_iUnion dV mV]
  refine tsum_congr fun v => ?_
  have e : V v = (fun y => y + (p.shift v - z)) ⁻¹' U v := by
    ext y
    simp only [V, U, mem_preimage, mem_ofPred_eq, ← add_sub_assoc, sub_add_cancel,
      add_sub_cancel_right, sub_add_eq_add_sub]
  rw [e, measure_preimage_add_right]

private lemma integral_fold_translate (p : Period) (z : Plane)
    {F G : Config → ℝ≥0∞} (mF : Measurable F) (mG : Measurable G)
    (he : ∀ {N : ℕ} {x : Fin N → Plane}, Function.Injective x → (∀ i, x i ∈ p.domain) →
      F (cf (p.fold ∘ fun i => x i + z)) = G (cf x)) :
    ∫⁻ S, F S ∂mQ p.domain = ∫⁻ S, G S ∂mQ p.domain := by
  rw [lintegral_mQ mF, lintegral_mQ mG]
  refine tsum_congr fun N => congrArg _ ?_
  have hm := measurePreserving_pi (fun _ : Fin N => volume.restrict p.domain)
    (fun _ => volume.restrict p.domain) (fun _ => p.preserving_fold_translate z)
  have m : Measurable fun x : Fin N → Plane => F (cf x) := mF.comp (measurable_cf _)
  unfold lI lb
  rw [volume_pi, Measure.restrict_pi_pi, ← hm.lintegral_comp m, ← Measure.restrict_pi_pi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_injective N),
    ae_restrict_mem (measurableSet_lb (Fin N) p.measurable_domain)] with x hi hx
  exact he hi (mem_lb.mp hx)

private lemma fold_translate_eq_iff (p : Period) (x y z : Plane) :
    p.fold (x + z) = p.fold (y + z) ↔ p.fold x = p.fold y := by
  have e (a b : Plane) : p.fold (p.fold a + b) = p.fold (a + b) := by
    rw [show p.fold a + b = a + b + p.shift (-p.index a) by
      rw [fold, p.shift_neg, sub_eq_add_neg, add_right_comm], p.fold_add]
  constructor
  · intro h
    simpa only [e, add_neg_cancel_right] using congrArg (fun a => p.fold (a + -z)) h
  · intro h
    rw [← e x z, ← e y z, h]

private lemma lift_cf_translate (p : Period) (z : Plane) {N : ℕ} {x : Fin N → Plane}
    (hx : ∀ i, x i ∈ p.domain) :
    p.lift (cf (p.fold ∘ fun i => x i + z)) = (p.lift (cf x)).shift z := by
  apply Config.ext'
  ext y
  obtain ⟨a, rfl⟩ : ∃ a, a + z = y := ⟨y - z, sub_add_cancel y z⟩
  rw [p.mem_lift, Config.mem_shift, p.mem_lift]
  change (∃ i, p.fold (x i + z) = p.fold (a + z)) ↔ ∃ i, x i = p.fold a
  exact exists_congr fun i => by rw [p.fold_translate_eq_iff, p.fold_id (hx i)]

private lemma wx_translate (m n : ℝ) (S : Config) (a z : Plane) :
    wx m n (S.shift z) (a + z) = wx m n S a := by
  let e : S.val ≃ (S.shift z).val := Equiv.Set.image (fun x => x + z) S.val (add_left_injective z)
  unfold wx
  rw [← e.tsum_eq]
  refine tsum_congr fun y => ?_
  change Gen.V m n (dist (a + z) (y.val + z)) = _
  rw [dist_add_right]

private lemma weight_cf_translate {m n : ℝ} (p : Period) (hn : 2 < n) (hm : n < m)
    (β μ : ℝ) (z : Plane) {N : ℕ} {x : Fin N → Plane}
    (hi : Function.Injective x) (hx : ∀ i, x i ∈ p.domain) :
    p.weight m n β μ (cf (p.fold ∘ fun i => x i + z)) = p.weight m n β μ (cf x) := by
  have hfi : Function.Injective (p.fold ∘ (fun i => x i + z)) := by
    intro i j h
    have e := (p.fold_translate_eq_iff (x i) (x j) z).mp h
    rw [p.fold_id (hx i), p.fold_id (hx j)] at e
    exact hi e
  have hc : p.central (cf x) = (cf x).val := inter_eq_left.mpr (range_subset_iff.mpr hx)
  unfold weight
  rw [p.cf_count hfi (fun _ => p.fold_mem _), p.cf_count hi hx, p.energy_eq hn hm,
    p.energy_eq hn hm, p.interaction_cf hfi, p.lift_cf_translate z hx]
  unfold interaction
  rw [hc, tsum_cf hi]
  simp only [wx_translate]

theorem gas_stationary {m n β μ : ℝ} (p : Period)
    (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (hb : 0 < β) :
    Stationary (p.gas m n β μ) := by
  refine ⟨p.gas_prob hp hn hm hb μ, fun z => ?_⟩
  ext A hA
  let f := A.indicator (1 : Config → ℝ≥0∞)
  have mf : Measurable f := measurable_one.indicator hA
  have mg : Measurable fun S : Config => f (S.shift z) := mf.comp (Config.measurable_shift' z)
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map mf (Config.measurable_shift' z), p.gas_integral hn hm β μ mg,
    p.gas_integral hn hm β μ mf]
  have mw := (p.measurable_weight hn hm β μ).ennreal_ofReal
  congr 1
  symm
  refine p.integral_fold_translate z (mw.mul (mf.comp p.measurable_lift))
    (mw.mul (mg.comp p.measurable_lift)) ?_
  intro N x hi hx
  rw [p.weight_cf_translate hn hm β μ z hi hx, p.lift_cf_translate z hx]

end Orient.Period
