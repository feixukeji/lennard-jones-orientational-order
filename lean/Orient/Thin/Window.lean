import Orient.Thin.FreeOrder
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! Integration in an ordinary bounded observation window. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin

variable {Λ : Set Plane}

lemma finite_inside (hb : Bornology.IsBounded Λ) (T : Config) : (T.val ∩ Λ).Finite := by
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  exact (T.2 R).subset fun y hy => ⟨hy.1,mem_closedBall_zero_iff.mpr (hR _ hy.2)⟩

def clip (hb : Bornology.IsBounded Λ) (T : Config) := (finite_inside hb T).toFinset

lemma mem_clip {hb : Bornology.IsBounded Λ} {T : Config} {x : Plane} :
    x ∈ clip hb T ↔ x ∈ T.val ∧ x ∈ Λ := (finite_inside hb T).mem_toFinset

lemma clip_conf (hb : Bornology.IsBounded Λ) {Y : Sites} (hy : ∀ y ∈ Y, y ∈ Λ) :
    clip hb (conf Y) = Y := by
  ext x
  exact mem_clip.trans (and_iff_left_of_imp (hy x))

lemma conf_clip (hb : Bornology.IsBounded Λ) {T : Config} (h : T.val ⊆ Λ) :
    conf (clip hb T) = T := by
  apply Config.ext'
  ext x
  exact mem_clip.trans (and_iff_left_of_imp fun hx => h hx)

def carry (hb : Bornology.IsBounded Λ) (f : Plane → Plane) (T : Config) :=
  conf ((clip hb T).image f)

lemma carry_cf (hb : Bornology.IsBounded Λ) (f : Plane → Plane) {N : ℕ}
    {x : Fin N → Plane} (hx : ∀ i, x i ∈ Λ) :
    carry hb f (cf x) = cf (f ∘ x) := by
  apply Config.ext'
  change ((↑((clip hb (cf x)).image f)) : Set Plane) = range _
  rw [Finset.coe_image,range_comp]
  congr 1
  ext y
  exact mem_clip.trans (and_iff_left_of_imp fun h => range_subset_iff.mpr hx h)

lemma carry_meas (hb : Bornology.IsBounded Λ) (hΛ : MeasurableSet Λ)
    {f : Plane → Plane} (hf : Measurable f) (hi : InjOn f Λ) : Measurable (carry hb f) := by
  apply Config.measurable_of_meas
  intro B hB
  have e (S : Config) : (carry hb f S).meas B = (S.inn Λ).meas (f ⁻¹' B) := by
    have he : (carry hb f S).val = f '' (S.val ∩ Λ) := by
      change (↑((clip hb S).image f) : Set Plane) = _
      rw [Finset.coe_image,clip,Finite.coe_toFinset]
    let E : (S.val ∩ Λ : Set Plane) ≃ (f '' (S.val ∩ Λ) : Set Plane) :=
      Equiv.ofBijective (fun x => ⟨f x, x.val,x.property,rfl⟩) (by
        constructor
        · exact fun x y h => Subtype.ext (hi x.property.2 y.property.2 (congrArg Subtype.val h))
        · rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
    rw [← lintegral_indicator_one hB, ← lintegral_indicator_one (hf hB),
      Config.lintegral_meas,Config.lintegral_meas,Config.inn_carrier,he,← E.tsum_eq]
    exact tsum_congr fun _ => rfl
  simp_rw [e]
  exact (Measure.measurable_coe (hf hB)).comp
    (Config.measurable_meas.comp (Config.measurable_inn hΛ))

lemma carry_integral (hb : Bornology.IsBounded Λ) (hΛ : MeasurableSet Λ) {Δ : Set Plane}
    {f : Plane → Plane} (hf : MeasurePreserving f (volume.restrict Λ) (volume.restrict Δ))
    (hi : InjOn f Λ) {F : Config → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ T, F (carry hb f T) ∂mQ Λ) = ∫⁻ T, F T ∂mQ Δ := by
  have hm : Measurable fun T => F (carry hb f T) := hF.comp (carry_meas hb hΛ hf.measurable hi)
  rw [lintegral_mQ hm,lintegral_mQ hF]
  refine tsum_congr fun N => congrArg _ ?_
  have mp := measurePreserving_pi (fun _ : Fin N => volume.restrict Λ)
    (fun _ => volume.restrict Δ) (fun _ => hf)
  have m : Measurable fun x : Fin N → Plane => F (cf x) := hF.comp (measurable_cf _)
  unfold lI lb
  rw [volume_pi,Measure.restrict_pi_pi,Measure.restrict_pi_pi,← mp.lintegral_comp m,
    ← Measure.restrict_pi_pi]
  exact setLIntegral_congr_fun (measurableSet_lb _ hΛ) fun _ hx => congrArg _ (carry_cf hb f (mem_lb.mp hx))

lemma iso_volume (f : Plane ≃ᵢ Plane) : MeasurePreserving f volume volume := by
  let e := f.toRealAffineIsometryEquiv
  have h : (fun x => e.linearIsometryEquiv x + f 0) = f := by
    funext x
    have he := e.map_vadd (0 : Plane) x
    simp only [vadd_eq_add,add_zero] at he
    exact he.symm
  rw [← h]
  exact (measurePreserving_add_right volume (f 0)).comp e.linearIsometryEquiv.measurePreserving

lemma ae_window (hb : Bornology.IsBounded Λ) (hΛ : MeasurableSet Λ) (X : Sites) :
    ∀ᵐ T ∂mQ Λ, T.val ⊆ Λ ∧ Disjoint X (clip hb T) := by
  have hm : MeasurableSet {T : Config | T.val ⊆ Λ ∧ Disjoint X (clip hb T)} := by
    have he := exists_point (p := fun (_ : Config) y => y ∉ Λ ∨ y ∈ X) measurable_id
      (measurable_snd (hΛ.compl.union X.finite_toSet.measurableSet))
    convert he.compl using 1
    ext T
    simp only [mem_ofPred_eq,mem_compl_iff,Finset.disjoint_left,mem_clip,id_eq,
      not_exists,not_and,not_or,not_not]
    grind
  rw [ae_iff]
  change mQ Λ {T : Config | T.val ⊆ Λ ∧ Disjoint X (clip hb T)}ᶜ = 0
  rw [← lintegral_indicator_one hm.compl,lintegral_mQ (measurable_one.indicator hm.compl)]
  refine ENNReal.tsum_eq_zero.mpr fun N => (mul_eq_zero.mpr (Or.inr ?_))
  rw [lI,← lintegral_zero (μ := volume.restrict (lb (Fin N) Λ))]
  refine lintegral_congr_ae ?_
  apply (ae_restrict_iff' (measurableSet_lb _ hΛ)).mpr
  filter_upwards [avoid X N] with x hx hx'
  apply indicator_of_notMem
  apply not_not.mpr
  refine ⟨range_subset_iff.mpr (mem_lb.mp hx'),Finset.disjoint_left.mpr ?_⟩
  intro y hy h'
  obtain ⟨i,rfl⟩ := (mem_clip.mp h').1
  exact hx i hy

lemma restrict_mQ {Δ : Set Plane} (hΛ : MeasurableSet Λ) (hΔ : MeasurableSet Δ) (hs : Λ ⊆ Δ)
    {F : Config → ℝ≥0∞} (hF : Measurable F)
    (h : ∀ T : Config, T.val ⊆ Δ → F T ≠ 0 → T.val ⊆ Λ) :
    ∫⁻ T, F T ∂mQ Δ = ∫⁻ T, F T ∂mQ Λ := by
  rw [lintegral_mQ hF,lintegral_mQ hF]
  refine tsum_congr fun N => congrArg _ ?_
  have he : lb (Fin N) Λ ⊆ lb (Fin N) Δ := fun _ hx =>
    mem_lb.mpr fun i => hs (mem_lb.mp hx i)
  rw [lI,lI,← lintegral_indicator (measurableSet_lb _ hΔ),
    ← lintegral_indicator (measurableSet_lb _ hΛ)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ lb (Fin N) Λ
  · rw [indicator_of_mem hx,indicator_of_mem (he hx)]
  rw [indicator_of_notMem hx]
  by_cases hy : x ∈ lb (Fin N) Δ
  · rw [indicator_of_mem hy]
    by_contra hne
    exact hx (mem_lb.mpr fun i => h _ (range_subset_iff.mpr (mem_lb.mp hy)) hne (mem_range_self i))
  exact indicator_of_notMem hy _

end Orient.Thin
