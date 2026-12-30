import LJLocal.GenBase
import LJLocal.Infinite

/-!
# Infinite configurations, for all exponents
-/

open Filter Topology

namespace LJ.Gen

open LJ
open LJ.Local (Good ev exists_near_lattice)

/-- A point that is regular with the larger radius `R + 4a` in the trace on a disc is regular in
the whole configuration. -/
lemma good_of_trace {ι κ : Type*} {x : ι → Plane} {z : κ → Plane} (hz : Function.Injective z)
    {R ε m : ℝ} (hR : 0 < R)
    (hT : Set.range x = Set.range z ∩ Metric.closedBall 0 m) {i : ι} {j₀ : κ} (hi : z j₀ = x i)
    (h : Good (R + 4 * aLJ) ε x i) : Good R ε z j₀ := by
  have ha := aLJ_pos
  obtain ⟨Q, σ, h1, h2⟩ := h
  have hxT : ∀ j, (∃ k, z k = x j) ∧ ‖x j‖ ≤ m := by
    intro j
    have : x j ∈ Set.range x := ⟨j, rfl⟩
    rw [hT, Set.mem_inter_iff, mem_closedBall_zero_iff] at this
    exact this
  choose τ hτ using fun j => (hxT j).1
  set y := x i with hy
  -- the point is far from the boundary of the disc
  have hdeep : ‖y‖ ≤ m - R - 3 * aLJ := by
    obtain ⟨u, hu, huy⟩ : ∃ u : Plane, ‖u‖ = 1 ∧ y = ‖y‖ • u := by
      by_cases hy0 : y = 0
      · refine ⟨!₂[1, 0], ?_, by rw [hy0, norm_zero, zero_smul]⟩
        have : ‖(!₂[1, 0] : Plane)‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
        exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp this
      · refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
        · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy0), one_smul]
    set ρ := R + 4 * aLJ with hρ
    have hρ0 : 0 < ρ := by positivity
    obtain ⟨p, hp⟩ := exists_near_lattice (Q.symm (ρ • u))
    have e1 : ‖ρ • u - Q (ev p)‖ ≤ 2 / 3 * aLJ := by
      have : ρ • u - Q (ev p) = Q (Q.symm (ρ • u) - ev p) := by
        rw [map_sub, Q.apply_symm_apply]
      rw [this, Q.norm_map]; exact hp
    have hρu : ‖ρ • u‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg hρ0.le, hu, mul_one]
    have e2 : ‖ev p‖ ≤ ρ + aLJ := by
      have h3 := norm_le_norm_add_norm_sub' (ev p) (Q.symm (ρ • u))
      rw [Q.symm.norm_map, hρu, norm_sub_rev] at h3
      linarith
    have e3 := h1 p e2
    have e4 := e3.trans (min_le_right _ _)
    have e5 : ‖y + ρ • u‖ = ‖y‖ + ρ := by
      have h6 : y + ρ • u = (‖y‖ + ρ) • u := by rw [add_smul ‖y‖ ρ u, ← huy]
      rw [h6, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
    have e6 : ‖y + ρ • u‖ - ‖x (σ p)‖ ≤ aLJ / 4 + 2 / 3 * aLJ := by
      refine (norm_sub_norm_le _ _).trans ?_
      have h7 : y + ρ • u - x (σ p) =
          (ρ • u - Q (ev p)) - (x (σ p) - y - Q (ev p)) := by abel
      rw [h7]
      exact (norm_sub_le _ _).trans (by linarith)
    have e7 := (hxT (σ p)).2
    linarith
  refine ⟨Q, fun p => τ (σ p), fun p hp => ?_, fun j hj => ?_⟩
  · have := h1 p (by linarith)
    rw [hτ, hi]; exact this
  · rw [hi] at hj
    obtain ⟨k, hk⟩ : z j ∈ Set.range x := by
      rw [hT]
      refine ⟨⟨j, rfl⟩, mem_closedBall_zero_iff.mpr ?_⟩
      have := norm_le_norm_add_norm_sub' (z j) y
      linarith
    obtain ⟨p, hp, e⟩ := h2 k (by rw [hk]; linarith)
    refine ⟨p, ?_, hz (by rw [hτ, e, hk])⟩
    have e3 := h1 p hp
    rw [e, hk] at e3
    have e4 := e3.trans (min_le_right _ _)
    have h3 := norm_le_norm_add_norm_sub' (Q (ev p)) (z j - y)
    rw [Q.norm_map, norm_sub_rev (Q (ev p))] at h3
    linarith

lemma regular_of_trace {a : ℝ} (ha : 0 < a) {ι κ : Type*} {x : ι → Plane} {z : κ → Plane}
    (hz : Function.Injective z) {R ε M : ℝ} (hR : 0 < R)
    (hT : Set.range x = Set.range z ∩ Metric.closedBall 0 M) {i : ι} {j₀ : κ} (hi : z j₀ = x i)
    (h : Regular a (R + 4 * a) ε x i) : Regular a R ε z j₀ := by
  have h0 := aLJ_pos
  rw [regular_iff ha] at h ⊢
  set c := aLJ / a with hc
  have hc0 : 0 < c := div_pos h0 ha
  have hca : c * a = aLJ := div_mul_cancel₀ _ ha.ne'
  rw [show c * (R + 4 * a) = c * R + 4 * aLJ by rw [← hca]; ring] at h
  refine good_of_trace (resc_injective ha hz) (m := c * M) (by positivity) ?_
    (by unfold resc; rw [hi]) h
  ext v
  constructor
  · rintro ⟨k, rfl⟩
    have h1 : x k ∈ Set.range x := ⟨k, rfl⟩
    rw [hT] at h1
    obtain ⟨⟨l, hl⟩, h2⟩ := h1
    refine ⟨⟨l, by unfold resc; rw [hl]⟩, ?_⟩
    rw [mem_closedBall_zero_iff] at h2 ⊢
    unfold resc
    rw [norm_smul, ← hc, Real.norm_of_nonneg hc0.le]
    exact mul_le_mul_of_nonneg_left h2 hc0.le
  · rintro ⟨⟨l, rfl⟩, h2⟩
    have h3 : z l ∈ Set.range x := by
      rw [hT]
      refine ⟨⟨l, rfl⟩, ?_⟩
      rw [mem_closedBall_zero_iff] at h2 ⊢
      unfold resc at h2
      rw [norm_smul, ← hc, Real.norm_of_nonneg hc0.le] at h2
      exact le_of_mul_le_mul_left h2 hc0
    obtain ⟨k, hk⟩ := h3
    exact ⟨k, by unfold resc; rw [hk]⟩

lemma Regular.mono {a R ε ε' : ℝ} (h : ε ≤ ε') {ι : Type*} {x : ι → Plane} {i : ι}
    (hr : Regular a R ε x i) : Regular a R ε' x i := by
  obtain ⟨Q, σ, h1, h2⟩ := hr
  exact ⟨Q, σ, fun p hp => (h1 p hp).trans (min_le_min h le_rfl), h2⟩

/-- Corollary 7.6 for all exponents. -/
theorem infiniteConfigurations : InfiniteConfigurations := by
  classical
  intro m n hn hm R ε hR hε X M T hT hsmall η hη
  have ha := spacing_pos hn hm
  set a := spacing m n with hadef
  obtain ⟨K, hK, hloc⟩ := localOrder m n hn hm
  rw [← hadef] at hloc
  set ε' := min ε (a / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by positivity)
  set C := K * max (R + 4 * a) a ^ 6 * (ε' ^ 2)⁻¹ with hCdef
  have hC : 0 < C := by
    have : 0 < max (R + 4 * a) a := lt_max_of_lt_right ha
    positivity
  filter_upwards [hsmall (η / C) (by positivity)] with k hk
  set x : Fin (T k).card → Plane := fun i => (((T k).equivFin.symm i).1 : Plane) with hx
  have hxinj : Function.Injective x := fun i j e =>
    (T k).equivFin.symm.injective (Subtype.ext e)
  have h1 := hloc (R + 4 * a) ε' (by positivity) hε'0 (min_le_right _ _) _ x hxinj
  have h2 : C * excess m n x ≤ η * (T k).card := by
    refine (mul_le_mul_of_nonneg_left hk hC.le).trans (le_of_eq ?_)
    field_simp
  refine le_trans ?_ (h1.trans h2)
  have hrange : Set.range x = Set.range (Subtype.val : X → Plane) ∩ Metric.closedBall 0 (M k) := by
    rw [Subtype.range_val, ← hT k]
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact ((T k).equivFin.symm i).2
    · intro hy; exact ⟨(T k).equivFin ⟨y, hy⟩, by rw [hx]; simp⟩
  unfold nDefective
  have key : ∀ y : {y : Plane // ∃ h : y ∈ X, y ∈ T k ∧
      ¬ Regular a R ε (Subtype.val : X → Plane) ⟨y, h⟩},
      ∃ i : {i : Fin (T k).card // ¬ Regular a (R + 4 * a) ε' x i}, x i.1 = y.1 := by
    rintro ⟨y, hyX, hyT, hbad⟩
    set i := (T k).equivFin ⟨y, hyT⟩ with hi
    have hxi : x i = y := by rw [hx]; simp [hi]
    refine ⟨⟨i, fun hg => hbad ?_⟩, hxi⟩
    exact regular_of_trace ha Subtype.val_injective hR hrange hxi.symm (hg.mono (min_le_left _ _))
  choose f hf using key
  have finj : Function.Injective f := fun a b e => Subtype.ext (by rw [← hf a, ← hf b, e])
  exact_mod_cast Nat.card_le_card_of_injective f finj

end LJ.Gen
