import Orient.PerLim.Gas

/-! Split the central Poisson integral at the folded window. The reference
configuration for the exterior has no particles in any copy of the window. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.Period
open PerLim
variable (p : Period) {m n : ℝ} {Λ : Set Plane}

lemma lift_folded_inn {Δ : Set Plane} (hΔ : p.SmallWindow Δ)
    {N : ℕ} {x : Fin N → Plane} (hx : ∀ i, x i ∈ Δ) :
    (p.lift (cf (p.fold ∘ x))).inn Δ = cf x := by
  apply Config.ext'
  rw [Config.inn_carrier]
  ext y
  rw [mem_inter_iff, p.mem_lift]
  constructor
  · rintro ⟨⟨i,hi⟩,hy⟩
    exact ⟨i,p.small_inj hΔ (hx i) hy hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i,rfl⟩,hx i⟩

lemma inserted_inn (hs : p.SmallWindow Λ) {S : Config} (hd : Disjoint (p.lift S).val Λ)
    {N : ℕ} {x : Fin N → Plane} (hx : ∀ i, x i ∈ Λ) :
    (p.lift (jn S (cf (p.fold ∘ x)))).inn Λ = cf x := by
  apply Config.ext'
  rw [p.lift_join,Config.inn_carrier]
  change ((p.lift (cf (p.fold ∘ x))).val ∪ (p.lift S).val) ∩ Λ = _
  rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hd,union_empty,
    ← Config.inn_carrier, p.lift_folded_inn hs hx]

lemma inserted_box {R : ℕ} (hs : p.SmallWindow (Exp.box R)) (S : Config)
    {N : ℕ} {x : Fin N → Plane} (hx : ∀ i, x i ∈ Exp.box R) :
    ib R (p.lift (jn S (cf (p.fold ∘ x)))) = ib R (jn (p.lift S) (cf x)) := by
  apply Config.ext'
  rw [p.lift_join, ib_carrier,ib_carrier]
  change ((p.lift (cf (p.fold ∘ x))).val ∪ (p.lift S).val) ∩ Exp.box R =
    (range x ∪ (p.lift S).val) ∩ Exp.box R
  rw [union_inter_distrib_right,union_inter_distrib_right,← Config.inn_carrier,
    p.lift_folded_inn hs hx,inter_eq_left.mpr (range_subset_iff.mpr hx)]
  rfl

lemma inserted_count (hp : 4 < p.L) (S : Config) {N : ℕ} {x : Fin N → Plane}
    (hi : Function.Injective (p.fold ∘ x)) (r) :
    cnt (p.lift (jn S (cf (p.fold ∘ x)))) r ≤ cnt (p.lift S) r + N := by
  rw [p.lift_join]
  let X := cf (p.fold ∘ x)
  have hm : (jn (p.lift S) (p.lift X)).meas ≤ (p.lift X).meas + (p.lift S).meas :=
    Measure.restrict_union_le _ _
  refine (hm (Exp.cell r)).trans ?_
  rw [Measure.add_apply,add_comm]
  have h := p.lift_count hp X r
  rw [p.cf_count hi (fun i => p.fold_mem _)] at h
  exact add_le_add_right h _

def insertAll (hb : Bornology.IsBounded Λ) (S T : Config) :=
  p.lift (jn S (p.folded hb T))

def ratioWeight (m n β μ : ℝ) (hb : Bornology.IsBounded Λ) (S T : Config) :=
  ENNReal.ofReal (p.weight m n β μ (jn S (p.folded hb T)) / p.weight m n β μ S)

lemma fiber (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (β μ : ℝ)
    (hb : Bornology.IsBounded Λ) (hΛ : MeasurableSet Λ) (hs : p.SmallWindow Λ)
    {R : ℕ} (hR : p.SmallWindow (Exp.box R)) {S : Config} (hd : Disjoint (p.lift S).val Λ) :
    Fiber m n β μ Λ R (p.lift S) (p.insertAll hb S) (p.ratioWeight m n β μ hb S) := by
  have mj := (measurable_jn' S).comp (p.measurable_folded hb hΛ hs)
  have mw := (p.measurable_weight hn hm β μ).comp mj
  refine ⟨p.measurable_lift.comp mj,(mw.div_const _).ennreal_ofReal,?_,?_,hd,p.lift_tf hp S hn,?_⟩
  · rw [insertAll,p.folded_empty,jn_emp]
  · rw [ratioWeight,p.folded_empty,jn_emp,weight,div_self (Real.exp_pos _).ne',ENNReal.ofReal_one]
  intro N x hi hx
  have hfi : Function.Injective (p.fold ∘ x) :=
    fun i j e => hi (p.small_inj hs (hx i) (hx j) e)
  have ht := p.inserted_inn hs hd hx
  dsimp only [insertAll,ratioWeight]
  rw [p.folded_cf hb hx]
  refine ⟨?_,ht,fun h => p.inserted_box hR S fun i => h (hx i),p.inserted_count hp S hfi,?_⟩
  · rw [p.lift_join]; exact subset_union_right
  · rw [p.weight_action,p.weight_action,← Real.exp_sub,p.action_add hp hn hm μ hi hfi hx hd ht]
    congr 2; ring

lemma integral_insert (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (β μ : ℝ)
    (hb : Bornology.IsBounded Λ) (hΛ : MeasurableSet Λ) (hs : p.SmallWindow Λ)
    {R : ℕ} (hR : p.SmallWindow (Exp.box R)) {S : Config} (hd : Disjoint (p.lift S).val Λ)
    {f : Config → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ T, ENNReal.ofReal (p.weight m n β μ (jn S T)) * f (p.lift (jn S T)) ∂mQ (p.fold '' Λ)) =
      ENNReal.ofReal (p.weight m n β μ S) * ∫⁻ T, p.ratioWeight m n β μ hb S T *
        f (p.insertAll hb S T) ∂mQ Λ := by
  have F := p.fiber hp hn hm β μ hb hΛ hs hR hd
  have h : Measurable fun T => p.ratioWeight m n β μ hb S T * f (p.insertAll hb S T) :=
    F.mw.mul (hf.comp F.mp)
  rw [← lintegral_const_mul _ h]
  refine p.integral_fold hΛ hs (((p.measurable_weight hn hm β μ).comp
    (measurable_jn' S)).ennreal_ofReal.mul (hf.comp (p.measurable_lift.comp
      (measurable_jn' S)))) (h.const_mul _) ?_
  intro N x hx
  unfold ratioWeight insertAll
  have hpos : 0 < p.weight m n β μ S := Real.exp_pos _
  rw [p.folded_cf hb hx, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']

theorem gas_refill (hp : 4 < p.L) (hn : 2 < n) (hm : n < m) (β μ : ℝ)
    (hb : Bornology.IsBounded Λ) (hΛ : MeasurableSet Λ) (hs : p.SmallWindow Λ)
    {R : ℕ} (hR : p.SmallWindow (Exp.box R)) :
    Refill m n β μ Λ R (p.gas m n β μ) := by
  intro f g hf hg h
  rw [p.gas_integral hn hm β μ hf,p.gas_integral hn hm β μ hg]
  refine mul_le_mul_right ?_ _
  let B := p.fold '' Λ
  have mB := p.measurable_image hΛ
  have mA := p.measurable_domain.diff mB
  have hB : B ⊆ p.domain := by rintro _ ⟨x,_,rfl⟩; exact p.fold_mem x
  have e : p.domain = (p.domain \ B) ∪ B := (sdiff_union_of_subset hB).symm
  let W := fun T => ENNReal.ofReal (p.weight m n β μ T)
  have mw : Measurable W := (p.measurable_weight hn hm β μ).ennreal_ofReal
  have mf : Measurable fun T => W T * f (p.lift T) := mw.mul (hf.comp p.measurable_lift)
  have mg : Measurable fun T => W T * g (p.lift T) := mw.mul (hg.comp p.measurable_lift)
  rw [e,lintegral_mQ_union mA mB disjoint_sdiff_left mf,
    lintegral_mQ_union mA mB disjoint_sdiff_left mg]
  refine lintegral_mQ_mono mA
    (Measurable.lintegral_prod_right' (f := fun q : Config × Config =>
      W (jn q.1 q.2) * f (p.lift (jn q.1 q.2))) (mf.comp measurable_jn))
    (Measurable.lintegral_prod_right' (f := fun q : Config × Config =>
      W (jn q.1 q.2) * g (p.lift (jn q.1 q.2))) (mg.comp measurable_jn))
    fun N x _ hx => ?_
  have hd : Disjoint (p.lift (cf x)).val Λ := by
    rw [disjoint_left]
    intro y hy hyΛ
    obtain ⟨i,hi⟩ := (p.mem_lift _ _).mp hy
    exact (hx i).2 ⟨y,hyΛ,hi.symm⟩
  unfold W
  rw [p.integral_insert hp hn hm β μ hb hΛ hs hR hd hf,
    p.integral_insert hp hn hm β μ hb hΛ hs hR hd hg]
  exact mul_le_mul_right (h _ _ _ (p.fiber hp hn hm β μ hb hΛ hs hR hd)) _

end Orient.Period
