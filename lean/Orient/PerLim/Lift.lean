import Orient.PerLim.Domain
import Orient.PerLim.Domination

/-! Measurability of the periodic extension, and bounds for its field. -/
noncomputable section
open MeasureTheory Set LJ LJ.Local LJ.Exp
open scoped ENNReal
namespace Orient.Period
variable (p : Period)

lemma mem_lift (S : Config) (x : Plane) : x ∈ (p.lift S).val ↔ p.fold x ∈ S.val := by
  constructor
  · intro h
    obtain ⟨y,hy,v,rfl⟩ := mem_iUnion₂.mp h
    change p.fold (p.shift v + y) ∈ S.val
    rw [add_comm,p.fold_add,p.fold_id hy.2]
    exact hy.1
  · exact fun h => mem_iUnion₂.mpr ⟨p.fold x,⟨h,p.fold_mem x⟩,p.index x,
      by dsimp only; rw [add_comm,fold,sub_add_cancel]⟩

lemma lift_join (S T : Config) : p.lift (jn S T) = jn (p.lift S) (p.lift T) := by
  apply Config.ext'
  ext x
  rw [p.mem_lift]
  change p.fold x ∈ T.val ∨ p.fold x ∈ S.val ↔ x ∈ (p.lift T).val ∨ x ∈ (p.lift S).val
  rw [p.mem_lift,p.mem_lift]

lemma lift_empty : p.lift emp = emp := by
  apply Config.ext'
  ext x
  rw [p.mem_lift]
  exact iff_of_false (by simp [emp]) (by simp [emp])

def base (S : Config) : Config :=
  ⟨p.central S,fun _ => (p.central_finite S).subset inter_subset_left⟩

lemma measurable_base : Measurable p.base := by
  rw [show p.base = fun S => S.inn p.domain from funext fun S =>
    Config.ext' (Config.inn_carrier S).symm]
  exact Config.measurable_inn p.measurable_domain

def latticeEquiv (S : Config) : p.central S × (ℤ × ℤ) ≃ (p.lift S).val :=
  Equiv.ofBijective (fun a => ⟨a.1.val + p.shift a.2, mem_iUnion₂.mpr
    ⟨a.1.val,a.1.property,a.2,add_comm _ _⟩⟩) (by
    constructor
    · intro a b he
      have h := p.unique a.1.property.2 b.1.property.2 (congrArg Subtype.val he)
      exact Prod.ext (Subtype.ext h.1) h.2
    · rintro ⟨z,hz⟩
      obtain ⟨x,hx,v,rfl⟩ := mem_iUnion₂.mp hz
      exact ⟨(⟨x,hx⟩,v),Subtype.ext (add_comm _ _)⟩)

lemma integral_lift (S : Config) (f : Plane → ℝ≥0∞) :
    ∫⁻ x, f x ∂(p.lift S).meas = ∫⁻ x, ∑' v, f (x + p.shift v) ∂(p.base S).meas := by
  rw [Config.lintegral_meas,Config.lintegral_meas,← (p.latticeEquiv S).tsum_eq,
    ENNReal.tsum_prod']
  rfl

lemma measurable_lift : Measurable p.lift := by
  apply Config.measurable_of_meas
  intro B hB
  simp_rw [← lintegral_indicator_one hB, p.integral_lift]
  exact Config.measurable_lintegral p.measurable_base
    (f := fun _ x => ∑' v, B.indicator 1 (x + p.shift v))
    (Measurable.tsum fun _ =>
      (measurable_one.indicator hB).comp (measurable_snd.add_const _))

lemma all_count (S : Config) : (p.base S).meas univ = (p.central S).ncard := by
  rw [Config.meas_apply _ MeasurableSet.univ,univ_inter]
  change Measure.count (p.central S) = _
  rw [Measure.count_apply_finite _ (p.central_finite S)]
  rw [Set.ncard_eq_toFinset_card _ (p.central_finite S)]

lemma cf_count {N : ℕ} {x : Fin N → Plane} (hi : Function.Injective x)
    (hx : ∀ i, x i ∈ p.domain) : (p.central (cf x)).ncard = N := by
  have he : p.central (cf x) = range x := inter_eq_left.mpr (range_subset_iff.mpr hx)
  rw [he,ncard_range_of_injective hi]
  simp

lemma cell_small (hp : 4 < p.L) (r : ℤ × ℤ) : p.SmallWindow (Exp.cell r) :=
  p.small_square _ (by simpa using hp)

lemma lift_count (hp : 4 < p.L) (S : Config) (r : ℤ × ℤ) :
    cnt (p.lift S) r ≤ (p.central S).ncard := by
  rw [cnt, ← lintegral_indicator_one (measurableSet_cell r),p.integral_lift,
    ← p.all_count, ← lintegral_one]
  refine lintegral_mono fun x => ?_
  by_cases h : ∃ v, x + p.shift v ∈ Exp.cell r
  · obtain ⟨v,hv⟩ := h
    rw [tsum_eq_single v,indicator_of_mem hv]
    · exact le_rfl
    intro w hw
    refine indicator_of_notMem (fun hy => ?_) _
    have e := p.small_inj (p.cell_small hp r) hy hv
      ((p.fold_add x w).trans (p.fold_add x v).symm)
    have h1 := p.shift_lower (sub_ne_zero.mpr hw)
    rw [p.shift_sub,add_left_cancel e,sub_self,norm_zero] at h1
    exact p.pos.not_ge h1
  · push Not at h
    simp only [indicator_of_notMem (h _),tsum_zero,zero_le]

lemma lift_tf_le (hp : 4 < p.L) (S : Config) (n : ℝ) (r : ℤ × ℤ) :
    Tf n (p.lift S) r ≤ kap n * (p.central S).ncard := by
  rw [← tsum_kw n r,← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun i => mul_le_mul_right (p.lift_count hp S i) _

lemma lift_tf (hp : 4 < p.L) (S : Config) {n : ℝ} (hn : 2 < n) (r : ℤ × ℤ) :
    Tf n (p.lift S) r ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (kap_ne_top hn) (ENNReal.natCast_ne_top _))
    (p.lift_tf_le hp S n r)

lemma lift_nb (hp : 4 < p.L) (S : Config) {n : ℝ} (hn : 2 < n) (a : Plane) :
    nb n (p.lift S) a ≠ ⊤ := nb_ne_top_of_Tf0 (by linarith) (p.lift_tf hp S hn 0) a

variable {Λ : Set Plane}

def folded (hb : Bornology.IsBounded Λ) (T : Config) : Config :=
  ⟨p.fold '' (T.val ∩ Λ), by
    obtain ⟨R,hR⟩ := hb.exists_norm_le
    have fin : (T.val ∩ Λ).Finite := (T.2 R).subset fun x hx =>
      ⟨hx.1,mem_closedBall_zero_iff.mpr (hR x hx.2)⟩
    exact fun _ => (fin.image _).subset inter_subset_left⟩

lemma folded_cf (hb : Bornology.IsBounded Λ) {N : ℕ} {x : Fin N → Plane}
    (hx : ∀ i, x i ∈ Λ) : p.folded hb (cf x) = cf (p.fold ∘ x) := by
  apply Config.ext'
  change p.fold '' (range x ∩ Λ) = range _
  rw [inter_eq_left.mpr (range_subset_iff.mpr hx),range_comp]

lemma folded_empty (hb : Bornology.IsBounded Λ) : p.folded hb emp = emp := by
  apply Config.ext'
  simp [folded,emp]

lemma measurable_folded (hb : Bornology.IsBounded Λ) (hΛ : MeasurableSet Λ)
    (hs : p.SmallWindow Λ) : Measurable (p.folded hb) := by
  apply Config.measurable_of_meas
  intro B hB
  have e (T : Config) : (p.folded hb T).meas B = (T.inn Λ).meas (p.fold ⁻¹' B) := by
    let e : (T.val ∩ Λ : Set Plane) ≃ (p.folded hb T).val :=
      Equiv.ofBijective (fun x => ⟨p.fold x, x.val, x.property, rfl⟩) (by
        constructor
        · exact fun x y h => Subtype.ext (p.small_inj hs x.property.2 y.property.2
            (congrArg Subtype.val h))
        · rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
    rw [← lintegral_indicator_one hB, ← lintegral_indicator_one (p.measurable_fold hB),
      Config.lintegral_meas,Config.lintegral_meas,Config.inn_carrier,← e.tsum_eq]
    exact tsum_congr fun _ => rfl
  simp_rw [e]
  exact (Measure.measurable_coe (p.measurable_fold hB)).comp
    (Config.measurable_meas.comp (Config.measurable_inn hΛ))

end Orient.Period
