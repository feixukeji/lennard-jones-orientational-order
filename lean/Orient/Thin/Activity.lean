import Orient.Thin.Smooth
import Mathlib.MeasureTheory.Integral.Pi

/-! Multiplicative tests and factorial densities of a finite gas. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal
namespace Orient.Thin
variable {p : Period} {g : Plane → ℝ} {F : Config → ℝ≥0∞}

def mult (p : Period) (g : Plane → ℝ) (S : Config) :=
  ENNReal.ofReal (∏ y ∈ sites p S, g y)

lemma mult_meas (p : Period) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) :
    Measurable (mult p g) :=
  (sites_prod p measurable_id (f := fun _ => g) (hg.comp measurable_snd)
    (fun _ x => h0 x)).ennreal_ofReal

lemma mult_integral (p : Period) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x)
    (hi : IntegrableOn g p.domain) :
    (∫⁻ S, mult p g S ∂mQ p.domain) = ENNReal.ofReal (Real.exp (∫ x in p.domain, g x)) := by
  let v := ∫ x in p.domain, g x
  have hv : 0 ≤ v := integral_nonneg h0
  have e (N : ℕ) : lI (Fin N) p.domain (mult p g) = ENNReal.ofReal (v^N) := by
    have h : lI (Fin N) p.domain (mult p g) =
        ∫⁻ x in lb (Fin N) p.domain, ENNReal.ofReal (∏ i, g (x i)) := by
      refine lintegral_congr_ae ?_
      apply (ae_restrict_iff' (measurableSet_lb (Fin N) p.measurable_domain)).mpr
      filter_upwards [ae_injective N] with x hx hD
      rw [mult,sites_cf (mem_lb.mp hD),Finset.prod_image hx.injOn]
    have hI : Integrable (fun x : Fin N → Plane => ∏ i, g (x i))
        (Measure.pi fun _ => volume.restrict p.domain) :=
      Integrable.fintype_prod (f := fun _ => g) fun _ => hi
    rw [h,lb,volume_pi,Measure.restrict_pi_pi,← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun x => Finset.prod_nonneg fun _ _ => h0 _),
      integral_fintype_prod_eq_prod (fun _ : Fin N => g),Finset.prod_const,Finset.card_univ,
      Fintype.card_fin]
  have h (N : ℕ) : (N.factorial : ℝ≥0∞)⁻¹ * lI (Fin N) p.domain (mult p g) =
      ENNReal.ofReal (v^N / N.factorial) := by
    rw [e,ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,ENNReal.div_eq_inv_mul]
  rw [lintegral_mQ (mult_meas p hg h0)]
  simp only [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (Real.summable_pow_div_factorial v)]
  have he : ∑' N : ℕ, v^N / N.factorial = Real.exp v := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [he]

def pinned (p : Period) (F : Config → ℝ≥0∞) (S : Config) :=
  ∫⁻ T, F (jn S T) ∂mQ p.domain

lemma pinned_meas (p : Period) (hF : Measurable F) : Measurable (pinned p F) :=
  (hF.comp measurable_jn).lintegral_prod_right'

theorem expand_mult (p : Period) (hF : Measurable F) (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) :
    (∫⁻ T, mult p (fun x => 1+g x) T * F T ∂mQ p.domain) =
      ∫⁻ S, mult p g S * pinned p F S ∂mQ p.domain := by
  have h1 : Measurable fun z : Config × Config => mult p g z.1 * F (jn z.1 z.2) :=
    ((mult_meas p hg h0).comp measurable_fst).mul (hF.comp measurable_jn)
  have h2 : Measurable fun T => mult p (fun x => 1+g x) T * F T :=
    (mult_meas p (measurable_const.add hg) fun x => add_nonneg zero_le_one (h0 x)).mul hF
  have e : (∫⁻ z : Config × Config, mult p g z.1 * F (jn z.1 z.2)
      ∂(mQ p.domain).prod (mQ p.domain)) = ∫⁻ S, mult p g S * pinned p F S ∂mQ p.domain := by
    rw [lintegral_prod _ h1.aemeasurable]
    exact lintegral_congr fun S => lintegral_const_mul (μ := mQ p.domain)
      (mult p g S) (hF.comp (measurable_jn' S))
  rw [← e,split_integral h1,lintegral_mQ h2]
  refine tsum_congr fun k => congrArg _ (lintegral_congr_ae ?_)
  apply (ae_restrict_iff' (measurableSet_lb _ p.measurable_domain)).mpr
  filter_upwards [ae_injective k] with x hi hx
  simp only [mult,split_join,sites_left (mem_lb.mp hx),sites_cf (mem_lb.mp hx),
    Finset.prod_one_add,Finset.powerset_image,Finset.sum_image (Finset.image_injective hi).injOn,
    Finset.powerset_univ,← Finset.sum_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => h0 _)]

lemma ae_inside (p : Period) : ∀ᵐ S ∂mQ p.domain, S.val ⊆ p.domain := by
  refine ae_mQ p.measurable_domain ?_ fun N x _ hx => range_subset_iff.mpr hx
  have m := exists_point (p := fun _ y => y ∉ p.domain) measurable_id
    (measurable_snd p.measurable_domain.compl)
  convert m.compl using 1
  ext S; simp [Set.subset_def]

lemma sites_join (p : Period) (S T : Config) :
    sites p (jn S T) = sites p S ∪ sites p T := by
  ext x
  rw [Finset.mem_union,mem_sites,mem_sites,mem_sites]
  change (x ∈ T.val ∨ x ∈ S.val) ∧ _ ↔ _
  tauto

lemma sites_disjoint {S T : Config} (h : Disjoint (p.central S) (p.central T)) :
    Disjoint (sites p S) (sites p T) :=
  Finset.disjoint_left.mpr fun _ hs ht => disjoint_left.mp h (mem_sites.mp hs) (mem_sites.mp ht)

lemma ae_sites_disjoint (p : Period) (S : Config) :
    ∀ᵐ T ∂mQ p.domain, Disjoint (sites p T) (sites p S) :=
  (ae_disjoint p S).mono fun _ h => sites_disjoint h

lemma sites_conf {X : Sites} (hX : ∀ x ∈ X, x ∈ p.domain) : sites p (conf X) = X := by
  ext x; rw [mem_sites]
  exact and_iff_left_of_imp (hX x)

end Orient.Thin
