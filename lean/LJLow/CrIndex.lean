import LJLow.CrRegion

/-! # Lemma 11.4. Comparison of indices outside the good squares -/

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform SchwartzMap
namespace LJ.Low.Index
open LJ SPair
variable {m n ℓ : ℝ} {G : ℕ → Ker} {i j : ℕ}

/-- The comparison is valid for any measurable separated regions and
any distinct configuration, with no count or boundary correction. -/
theorem compare_regions (P : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (H : P.K.RootSequence G) (hji : j < i) :
    ∀ᶠ β : ℝ in atTop, ∀ A U : Set Plane, MeasurableSet A → MeasurableSet U →
      Bornology.IsBounded U → (∀ z ∈ A, ∀ y ∈ U, β ^ (1 / 300 : ℝ) ≤ dist z y) →
      ∀ (S : Finset Site) {ι : Type*} [Fintype ι] (x : ι → Plane),
      Function.Injective (Sum.elim x fun p : {p : Site // p ∉ S} => triPoint ℓ p.1) →
      energy P (G j) (frY ℓ S x) A ≤
        8 * energy P (G i) (frY ℓ S x) Uᶜ + (β ^ 4)⁻¹ * P.dB S x := by
  obtain ⟨ψ,hψ,hg⟩ := ratio_operator H hji
  filter_upwards [eventually_gt_atTop (0:ℝ),local_norm hψ] with β hb ht
  intro A U hA hU hu hs S ι _ x hx
  have hsub : A ⊆ Uᶜ := fun z hz h => by
    have h' := hs z hz z h
    rw [dist_self] at h'
    exact (not_lt.mpr h') (by positivity)
  have hp := (pair_summable P hl hx A).tsum_le_tsum (pair_mono P _ hsub) (pair_summable P hl hx Uᶜ)
  have hn0 : 0 ≤ ∑' p, pairTerm P (frY ℓ S x) Uᶜ p := tsum_nonneg (pair_pos P (frY ℓ S x) Uᶜ)
  obtain ⟨g,hg1,hg2⟩ := hg (sgn S ι) (spt ℓ S x)
  have he := ht A U hA hU hu hs g
  have he1 : ∀ z, ‖g z‖ ^ 2 = signal (G i) (frY ℓ S x) z ^ 2 := fun z => by
    rw [signed_signal P hl hx (H.minor i),hg1,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have he2 : ∀ z, ‖conv ψ g z‖ ^ 2 = signal (G j) (frY ℓ S x) z ^ 2 := fun z => by
    rw [signed_signal P hl hx (H.minor j),hg2,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp_rw [he1,he2] at he
  have hd := (energy_total P hn hm hl hx (H.minor i)).2
  unfold energy at hd ⊢
  rw [setIntegral_univ] at hd
  have he3 : (∫ z, signal (G i) (frY ℓ S x) z ^ 2) ≤ 2 * P.dB S x :=
    (le_add_of_nonneg_left (tsum_nonneg (pair_pos _ _ _))).trans hd
  linarith only [hp,hn0,he,mul_le_mul_of_nonneg_left he3 (show 0 ≤ (β ^ 4)⁻¹ by positivity)]

/-- The good squares can be any finite subfamily, even one selected
from the configuration by an energy test. -/
def interiors (Q : Finset Plane) (M r : ℝ) : Set Plane := ⋃ q ∈ Q, Sqi q M r

lemma interiors_compact (Q : Finset Plane) (M r : ℝ) : IsCompact (interiors Q M r) :=
  Q.finite_toSet.isCompact_biUnion (fun q _ => isCompact_Sqi q M r)

lemma separated (Q : Finset Plane) (M ρ : ℝ) :
    ∀ z ∈ (interiors Q M (18 * ρ))ᶜ, ∀ y ∈ interiors Q M (19 * ρ), ρ ≤ dist z y := by
  intro z hz y hy
  obtain ⟨q,hq,h⟩ := mem_iUnion₂.mp hy
  by_contra! hd
  rw [dist_eq_norm] at hd
  exact hz (mem_iUnion₂.mpr ⟨q,hq, Sqi_mono (by linarith : 18 * ρ ≤ 19 * ρ - ρ)
    (Sqi_near h hd.le)⟩)

/-- Lemma 11.4 with the constant 32 as printed. -/
theorem index_comparison (P : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (H : P.K.RootSequence G) (hji : j < i) :
    ∀ᶠ β : ℝ in atTop, ∀ (Q : Finset Plane) (M : ℝ) (S : Finset Site)
      {ι : Type*} [Fintype ι] (x : ι → Plane),
      Function.Injective (Sum.elim x fun p : {p : Site // p ∉ S} => triPoint ℓ p.1) →
      let ρ := β ^ (1 / 300 : ℝ)
      energy P (G j) (frY ℓ S x) (interiors Q M (18 * ρ))ᶜ ≤
        32 * energy P (G i) (frY ℓ S x) (interiors Q M (19 * ρ))ᶜ + (β ^ 4)⁻¹ * P.dB S x := by
  filter_upwards [compare_regions P hn hm hl H hji] with β hb
  intro Q M S ι _ x hx
  have hc := interiors_compact Q M (19 * β ^ (1 / 300 : ℝ))
  refine (hb _ _ (interiors_compact Q M _).measurableSet.compl hc.measurableSet hc.isBounded
    (separated Q M _) S x hx).trans (add_le_add_left (mul_le_mul_of_nonneg_right (by norm_num) ?_) _)
  exact add_nonneg (tsum_nonneg (pair_pos _ _ _)) (integral_nonneg fun _ => sq_nonneg _)

end LJ.Low.Index
