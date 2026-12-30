import LJLow.HeatM
import LJLow.ProofFrozen

/-!
# The lower bound for the specific heat with frozen boundary conditions
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ LJ.Local LowStatement

/-! ### Consequences of the bounds for the mean energy -/

/-- The mean energy, from the free energy at two temperatures. -/
lemma Ens.mean_le {N : ℕ} {Λ : Set Plane} {U : (Fin N → Plane) → ℝ} {c β θ D D' : ℝ} (E : Ens Λ U c) (hβ : 0 < β)
    (h1 : |LZ Λ U c β + N * Real.log β + N * θ| ≤ D)
    (h2 : |LZ Λ U c (β / 2) + N * Real.log (β / 2) + N * θ| ≤ D') :
    β * mean β Λ U (fun x => U x - c) ≤ 2 * N + 2 * D + 2 * D' := by
  have h3 := E.jensen (γ := β / 2) hβ (by positivity)
  have h4 := (abs_le.mp h1).1
  have h5 := (abs_le.mp h2).2
  rw [Real.log_div hβ.ne' two_ne_zero] at h5
  have h6 : (N : ℝ) * Real.log 2 ≤ N * 1 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)
  have e : (β / 2 - β) * mean β Λ U (fun x => U x - c) = -(β * mean β Λ U (fun x => U x - c)) / 2 := by ring
  rw [e] at h3
  rw [mul_sub] at h5
  linarith

/-! ### Systems without translations -/

namespace Sys

variable {N : ℕ} {A : Sys N} [Unique A.K]

lemma pt_unique (x : Fin N → Plane) : A.pt x = Sum.elim x A.f ∘ Sum.map Prod.fst id := by
  funext j
  rcases j with ⟨i, k⟩ | p
  · rw [pt_inl, Subsingleton.elim k 0, map_zero, add_zero]; rfl
  · rfl

lemma inj_unique {x : Fin N → Plane} (h : Function.Injective (Sum.elim x A.f)) : A.Inj x := by
  unfold Inj
  rw [pt_unique]
  refine h.comp (Function.Injective.sumMap (fun q q' hq => ?_) Function.injective_id)
  exact Prod.ext hq (Subsingleton.elim _ _)

lemma range_unique (x : Fin N → Plane) : range (A.pt x) = range (Sum.elim x A.f) := by
  rw [pt_unique, range_comp]
  have : Function.Surjective (Sum.map Prod.fst id : A.J → Fin N ⊕ A.F) :=
    Function.Surjective.sumMap (fun i => ⟨(i, default), rfl⟩) Function.surjective_id
  rw [this.range_eq, image_univ]

lemma en_unique {m n : ℝ} (hs : ∀ z, Summable fun p : A.F => Gen.V m n ‖z - A.f p‖) (x : Fin N → Plane) :
    A.en m n x = 1 / 2 * ∑ i, ∑ i', Gen.V m n ‖x i - x i'‖ + ∑ i, ∑' p : A.F, Gen.V m n ‖x i - A.f p‖ := by
  have : Fintype A.K := Unique.fintype
  unfold en
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : Summable ((fun j => A.wt j * Gen.V m n ‖x i - A.pt x j‖) ∘ Sum.inr) := by
    refine (hs (x i)).congr fun p => ?_
    simp only [Function.comp_apply, wt, Sum.elim_inr, one_mul, pt_inr]
  have h2 : Summable ((fun j => A.wt j * Gen.V m n ‖x i - A.pt x j‖) ∘ Sum.inl) := (hasSum_fintype _).summable
  rw [Summable.tsum_sum h2 h1, tsum_fintype, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Fintype.sum_unique, pt_inl, Subsingleton.elim (default : A.K) 0, map_zero, add_zero]; rfl
  · refine tsum_congr fun p => ?_
    simp only [wt, Sum.elim_inr, one_mul, pt_inr]

lemma sm_unique {n : ℝ} (hs : ∀ z, Summable fun p : A.F => dcy n (z - A.f p)) (x : Fin N → Plane) (z : Plane) :
    Summable fun j => dcy n (z - A.pt x j) := by
  have : Fintype A.K := Unique.fintype
  exact Summable.sum _ (hasSum_fintype _).summable (hs z)

end Sys

/-- The estimates for the excess of a configuration, in the form in which they are used for systems. -/
lemma IsCfg.sys {m n ℓ c₀ δ : ℝ} {S : SPair m n ℓ} {N : ℕ} {A : Sys N} {x : Fin N → Plane} (hi : A.Inj x)
    (h : IsCfg S c₀ (range (A.pt x)) δ) : 0 ≤ δ ∧
      (∀ T : Finset (Fin N × Fin N), (∀ q ∈ T, q.1 ≠ q.2) → ∑ q ∈ T, S.w (x q.1 - x q.2) ≤ 2 * δ) ∧
      ∀ T : Finset (Fin N), (∀ i ∈ T, ¬ HexS ℓ (1 / 50) (range (A.pt x)) (x i)) → c₀ * T.card ≤ δ := by
  classical
  have ex : ∀ i, A.pt x (Sum.inl (i, 0)) = x i := fun i => by rw [Sys.pt_inl, map_zero, add_zero]
  have hm : ∀ i, x i ∈ range (A.pt x) := fun i => ⟨_, ex i⟩
  have hx : Function.Injective x := fun i i' hii => by
    have := hi ((ex i).trans (hii.trans (ex i').symm))
    exact congrArg Prod.fst (Sum.inl.inj this)
  refine ⟨h.nonneg, fun T hT => ?_, fun T hT => ?_⟩
  · obtain ⟨G, h1, -, h0, h2, -, -⟩ := S.exists_G one_pos
    obtain ⟨Γ, -, -, -, hk⟩ := h.k1 G h2 h1 h0
    have h3 := hk (T.image fun q => (x q.1, x q.2)) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨hm _, hm _, fun h => hT p hp (hx h)⟩
    rw [Finset.sum_image fun p _ q _ hpq => by
      have := Prod.mk.inj hpq
      exact Prod.ext (hx this.1) (hx this.2)] at h3
    have h4 : 0 ≤ ∫ y, Γ y ^ 2 := integral_nonneg fun y => sq_nonneg _
    linarith
  · have h3 := h.k2 (T.image x) fun p hp => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hm i, hT i hi⟩
    rwa [Finset.card_image_of_injective _ hx] at h3

/-! ### The frozen system -/

/-- The system with frozen boundary conditions. -/
noncomputable def frzSys (ℓ : ℝ) (S : Finset Site) (N : ℕ) : Sys N where
  K := PUnit
  F := {p : Site // p ∉ S}
  b := 0
  f p := triPoint ℓ p.1

noncomputable instance (ℓ : ℝ) (S : Finset Site) (N : ℕ) : Unique (frzSys ℓ S N).K := inferInstanceAs (Unique PUnit)

/-- Every point belongs to a Voronoi cell. -/
lemma exists_voronoi {ℓ : ℝ} (hℓ : 0 < ℓ) (y : Plane) : ∃ p, y ∈ voronoi ℓ p := by
  have h5 := finite_sites_ball hℓ y ℓ hℓ.le
  obtain ⟨q, hq⟩ := exists_near hℓ y
  have hne : h5.toFinset.Nonempty := ⟨q, h5.mem_toFinset.mpr (hq.trans (by linarith))⟩
  obtain ⟨p, hp, hmin⟩ := h5.toFinset.exists_min_image (fun p => ‖y - triPoint ℓ p‖) hne
  refine ⟨p, fun r => ?_⟩
  by_cases hr : ‖y - triPoint ℓ r‖ ≤ ℓ
  · exact hmin r (h5.mem_toFinset.mpr hr)
  · exact (h5.mem_toFinset.mp hp).trans (not_le.mp hr).le

section
variable {m n ℓ : ℝ} (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ)
include hℓ

/-- Separated points near the boundary of the union of Voronoi cells. -/
lemma frz_bdry (r₀ : ℝ) : ∃ K : ℕ, ∀ (S : Finset Site) (T : Finset Plane),
    (∀ z ∈ T, z ∈ voronoiUnion ℓ S ∧ ¬ Metric.closedBall z r₀ ⊆ voronoiUnion ℓ S) →
    (∀ z ∈ T, ∀ z' ∈ T, z ≠ z' → 9 / 10 * ℓ ≤ ‖z - z'‖) → (T.card : ℝ) ≤ K * (bdr ℓ (2 * ℓ + r₀) S).card := by
  classical
  obtain ⟨K, hK⟩ := sep_ball (show 0 < 9 / 10 * ℓ by positivity) ℓ
  refine ⟨K, fun S T hT hsep => ?_⟩
  have h1 : ∀ z, ∃ s : Site, z ∈ T → s ∈ bdr ℓ (2 * ℓ + r₀) S ∧ ‖z - triPoint ℓ s‖ ≤ ℓ := fun z => by
    by_cases hz : z ∈ T
    · obtain ⟨h2, h3⟩ := hT z hz
      obtain ⟨y, hy, hyS⟩ := Set.not_subset.mp h3
      obtain ⟨s, hs, h4⟩ := (mem_voronoiUnion S).mp h2
      obtain ⟨p, hp⟩ := exists_voronoi hℓ y
      have hpS : p ∉ S := fun h => hyS ((mem_voronoiUnion S).mpr ⟨p, h, hp⟩)
      have h5 := voronoi_dist hℓ h4
      refine ⟨s, fun _ => ⟨Finset.mem_filter.mpr ⟨hs, p, hpS, ?_⟩, h5⟩⟩
      have h6 := voronoi_dist hℓ hp
      have h7 : ‖y - z‖ ≤ r₀ := mem_closedBall_iff_norm.mp hy
      have e : triPoint ℓ s - triPoint ℓ p = -(z - triPoint ℓ s) + -(y - z) + (y - triPoint ℓ p) := by abel
      rw [e]
      refine norm_add₃_le.trans ?_
      rw [norm_neg, norm_neg]; linarith
    · exact ⟨0, fun h => absurd h hz⟩
  choose s hs using h1
  have h2 := card_fiber_le (h := s) (P := bdr ℓ (2 * ℓ + r₀) S) (fun z hz => (hs z hz).1) (K := K) fun q _ => by
    refine hK _ id (triPoint ℓ q) (fun a ha a' ha' hne => hsep a (Finset.mem_filter.mp ha).1 a' (Finset.mem_filter.mp ha').1 hne) fun a ha => ?_
    obtain ⟨h3, rfl⟩ := Finset.mem_filter.mp ha
    exact (hs a h3).2
  exact_mod_cast h2

lemma frozenBox_voronoi (S : Finset Site) : FrozenBox ℓ S (voronoiUnion ℓ S) := by
  refine ⟨(isClosed_voronoiUnion S).measurableSet, fun p hp z hz => (mem_voronoiUnion S).mpr ⟨p, hp, fun q => ?_⟩, Subset.rfl⟩
  by_cases hq : q = p
  · rw [hq]
  · have h1 := norm_triPoint_pos hℓ (sub_ne_zero.mpr hq)
    have h2 : ‖z - triPoint ℓ p‖ ≤ ℓ / 100 := mem_closedBall_iff_norm.mp hz
    have h3 : triPoint ℓ (q - p) = (z - triPoint ℓ p) - (z - triPoint ℓ q) := by rw [← triPoint_sub]; abel
    have h4 := norm_sub_le (z - triPoint ℓ p) (z - triPoint ℓ q)
    rw [← h3] at h4; linarith

include hn hm

/-- The assumptions on the system hold. -/
lemma frz_hyp (hℓa : ℓ ≤ Gen.spacing m n) : ∃ (P : SPair m n ℓ) (c₀ : ℝ), 0 < c₀ ∧ ∀ S : Finset Site, S.Nonempty →
    (frzSys ℓ S S.card).Hyp P c₀ (crystalEnergy m n ℓ S) (voronoiUnion ℓ S) (frozenEnergy m n ℓ S) := by
  obtain ⟨P, -, c₀, hc₀, hP⟩ := exists_good hn hm hℓ hℓa
  refine ⟨P, c₀, hc₀, fun S hS => ?_⟩
  have E : Ens (voronoiUnion ℓ S) (N := S.card) (frozenEnergy m n ℓ S) (crystalEnergy m n ℓ S) := frozen_ens hn hm hℓ S hℓa hS (frozenBox_voronoi hℓ S)
  have cfg : ∀ x ∈ confs (voronoiUnion ℓ S) S.card, (frzSys ℓ S S.card).Inj x →
      IsCfg P c₀ (range ((frzSys ℓ S S.card).pt x)) (frozenEnergy m n ℓ S x - crystalEnergy m n ℓ S) := fun x hx hi => by
    have hxi : Function.Injective x := fun i i' hii => by
      have h1 := hi (a₁ := Sum.inl (i, 0)) (a₂ := Sum.inl (i', 0)) (by rw [Sys.pt_inl, Sys.pt_inl, hii])
      exact congrArg Prod.fst (Sum.inl.inj h1)
    have h1 := hP S x (elim_injective hℓ S hxi hx)
    rw [Sys.range_unique]
    unfold SPair.dB at h1
    rw [Fintype.card_fin, sub_self, mul_zero, sub_zero] at h1
    exact h1
  refine ⟨E, voronoiUnion_bounded hℓ S, ⟨0, fun x => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Sys.en_unique (fun z => (summable_V hn hm hℓ z).subtype _), add_zero]; rfl
  · exact Sys.sm_unique fun z => (summable_dcy hℓ hn z).subtype _
  · intro p p' hne
    have h1 := norm_triPoint_pos hℓ (sub_ne_zero.mpr fun h : p.1 = p'.1 => hne (Subtype.ext h))
    rwa [← triPoint_sub] at h1
  · exact fun _ k => Subsingleton.elim _ _
  · rintro x hx (⟨i, k⟩ | p) hj
    · exact ⟨i, by rw [Subsingleton.elim k 0]⟩
    · exact absurd (site_voronoiUnion hℓ S hj) p.2
  · filter_upwards [ae_injective] with x hx hxΛ
    exact Sys.inj_unique (elim_injective hℓ S hx hxΛ)
  · exact fun x hx hi => ((cfg x hx hi).sys hi).1
  · exact fun x hx hi => ((cfg x hx hi).sys hi).2.1
  · exact fun x hx hi => ((cfg x hx hi).sys hi).2.2

/-- **Theorem 1.6 (a).** -/
theorem frozen_heat (hℓa : ℓ ≤ Gen.spacing m n) {η : ℝ} (hη : 0 < η) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∃ r C : ℝ, 0 ≤ C ∧
    ∀ S : Finset Site, S.Nonempty →
      (1 - η) * S.card - C * (bdr ℓ r S).card ≤ β ^ 2 * evar β (voronoiUnion ℓ S) (N := S.card) (frozenEnergy m n ℓ S) := by
  obtain ⟨P, c₀, hc₀, hyp⟩ := frz_hyp hn hm hℓ hℓa
  obtain ⟨η', hη'd⟩ : ∃ η', η' = η / 7 := ⟨_, rfl⟩
  have hη' : 0 < η' := by rw [hη'd]; positivity
  obtain ⟨r₀, β₁, hr₀, hβ₁, h1⟩ := Sys.heat_lower hn hm hℓ P hc₀ hη'
  obtain ⟨β₂, hβ₂, h2⟩ := frozen_abs hn hm hℓ hℓa one_pos
  obtain ⟨K, hK⟩ := frz_bdry hℓ r₀
  refine ⟨max β₁ (2 * β₂), by positivity, fun β hβ => ?_⟩
  have hb1 : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hb2 : 2 * β₂ ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨r₁, C₁, hC₁, h3⟩ := h2 β (by linarith)
  obtain ⟨r₂, C₂, hC₂, h4⟩ := h2 (β / 2) (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = max (2 * ℓ + r₀) (max r₁ r₂) := ⟨_, rfl⟩
  refine ⟨r, K + η' * (2 * C₁ + 2 * C₂), by positivity, fun S hS => ?_⟩
  have H := hyp S hS
  have g0 := bdr_mono ℓ (show 2 * ℓ + r₀ ≤ r by rw [hr]; exact le_max_left _ _) S
  have g1 := bdr_mono ℓ (show r₁ ≤ r by rw [hr]; exact (le_max_left _ _).trans (le_max_right _ _)) S
  have g2 := bdr_mono ℓ (show r₂ ≤ r by rw [hr]; exact (le_max_right _ _).trans (le_max_right _ _)) S
  have k0 : ((bdr ℓ (2 * ℓ + r₀) S).card : ℝ) ≤ (bdr ℓ r S).card := by exact_mod_cast g0
  have k1 : ((bdr ℓ r₁ S).card : ℝ) ≤ (bdr ℓ r S).card := by exact_mod_cast g1
  have k2 : ((bdr ℓ r₂ S).card : ℝ) ≤ (bdr ℓ r S).card := by exact_mod_cast g2
  have h5 := h1 β hb1 H (K * (bdr ℓ (2 * ℓ + r₀) S).card) (hK S)
  have h6 := H.ens.mean_le (by linarith) (h3 S hS _ (frozenBox_voronoi hℓ S)) (h4 S hS _ (frozenBox_voronoi hℓ S))
  have m0 := mul_le_mul_of_nonneg_left k0 (Nat.cast_nonneg K)
  have m1 := mul_le_mul_of_nonneg_left k1 hC₁
  have m2 := mul_le_mul_of_nonneg_left k2 hC₂
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (bdr ℓ r S).card := ⟨_, rfl⟩
  rw [← hb] at m0 m1 m2 ⊢
  have h7 : β * mean β (voronoiUnion ℓ S) (frozenEnergy m n ℓ S) (fun x : Fin S.card → Plane => frozenEnergy m n ℓ S x - crystalEnergy m n ℓ S) ≤
      6 * S.card + (2 * C₁ + 2 * C₂) * b := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 hη'.le
  have h9 : η = 7 * η' := by rw [hη'd]; ring
  refine le_trans ?_ h5
  rw [h9]
  linarith

end

end LJ.Low