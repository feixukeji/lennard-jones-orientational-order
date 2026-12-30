import LJLocal.Local

/-!
# Arbitrary infinite configurations
-/

open Filter Topology

namespace LJ.Local

open LJ

/-- A particle that is regular with the larger radius `R + 4a` inside the trace on a disc is
regular in the whole configuration. -/
lemma good_of_good_trace {R ε : ℝ} (hR : 0 < R) (X : Set Plane) (m : ℝ) (T : Finset Plane)
    (hT : (T : Set Plane) = X ∩ Metric.closedBall 0 m) {y : Plane} (hy : y ∈ T)
    (hyX : y ∈ X) (i : Fin T.card) (hi : ((T.equivFin.symm i).1 : Plane) = y)
    (h : Good (R + 4 * aLJ) ε (fun i : Fin T.card => ((T.equivFin.symm i).1 : Plane)) i) :
    Good R ε (Subtype.val : X → Plane) ⟨y, hyX⟩ := by
  classical
  have ha := aLJ_pos
  obtain ⟨Q, π, h1, h2⟩ := h
  set x : Fin T.card → Plane := fun i => ((T.equivFin.symm i).1 : Plane) with hx
  have hxi : x i = y := hi
  have hxT : ∀ j, x j ∈ X ∧ ‖x j‖ ≤ m := by
    intro j
    have : x j ∈ (T : Set Plane) := (T.equivFin.symm j).2
    rw [hT, Set.mem_inter_iff, mem_closedBall_zero_iff] at this
    exact this
  -- the particle is far from the boundary of the disc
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
    rw [hxi] at e3
    have e4 := e3.trans (min_le_right _ _)
    have e5 : ‖y + ρ • u‖ = ‖y‖ + ρ := by
      have h6 : y + ρ • u = (‖y‖ + ρ) • u := by rw [add_smul ‖y‖ ρ u, ← huy]
      rw [h6, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
    have e6 : ‖y + ρ • u‖ - ‖x (π p)‖ ≤ aLJ / 4 + 2 / 3 * aLJ := by
      refine (norm_sub_norm_le _ _).trans ?_
      have h7 : y + ρ • u - x (π p) =
          (ρ • u - Q (ev p)) - (x (π p) - y - Q (ev p)) := by abel
      rw [h7]
      exact (norm_sub_le _ _).trans (by linarith)
    have e7 := (hxT (π p)).2
    linarith
  have hback : ∀ j : X, ‖(j : Plane) - y‖ ≤ R → (j : Plane) ∈ T := by
    intro j hj
    have : (j : Plane) ∈ (T : Set Plane) := by
      rw [hT]
      refine ⟨j.2, mem_closedBall_zero_iff.mpr ?_⟩
      have := norm_le_norm_add_norm_sub' (j : Plane) y
      linarith
    exact this
  have hmemX : ∀ j, x j ∈ X := fun j => (hxT j).1
  set πX : ℤ × ℤ → X := fun p => ⟨x (π p), hmemX _⟩ with hπX
  refine ⟨Q, πX, fun p hp => ?_, fun j hj => ?_⟩
  · have := h1 p (by linarith)
    rw [hxi] at this
    exact this
  · have hjT := hback j hj
    set k := T.equivFin ⟨j.1, hjT⟩ with hk
    have hxk : x k = j.1 := by rw [hx]; simp [hk]
    have hjy : ‖x k - x i‖ ≤ R + 4 * aLJ := by
      rw [hxk, hxi]
      have : ‖(j : Plane) - y‖ ≤ R := hj
      linarith
    obtain ⟨p, hp, e⟩ := h2 k hjy
    refine ⟨p, ?_, Subtype.ext (show x (π p) = j.1 by rw [e, hxk])⟩
    have e3 := h1 p hp
    rw [e, hxk, hxi] at e3
    have e4 := e3.trans (min_le_right _ _)
    have h3 := norm_le_norm_add_norm_sub' (Q (ev p)) ((j : Plane) - y)
    rw [Q.norm_map, norm_sub_rev (Q (ev p))] at h3
    have : ‖(j : Plane) - y‖ ≤ R := hj
    linarith

/-- Arbitrary infinite configurations. -/
theorem infiniteConfigurations_of_aux (D : AuxData) : InfiniteConfigurations := by
  classical
  intro R ε hR hε X T hT hsmall η hη
  have ha := aLJ_pos
  obtain ⟨C, hC, hS1⟩ := localOrder_of_aux D (R + 4 * aLJ) ε (by positivity) hε
  filter_upwards [hsmall (η / C) (by positivity)] with m hm
  set x : Fin (T m).card → Plane := fun i => (((T m).equivFin.symm i).1 : Plane) with hx
  have hxinj : Function.Injective x := fun i j e =>
    (T m).equivFin.symm.injective (Subtype.ext e)
  have h1 := hS1 _ x hxinj
  have h2 : C * excess x ≤ η * (T m).card := by
    refine (mul_le_mul_of_nonneg_left hm hC.le).trans (le_of_eq ?_)
    field_simp
  refine le_trans ?_ (h1.trans h2)
  unfold nBad
  have key : ∀ y : {y : Plane // ∃ h : y ∈ X, y ∈ T m ∧
      ¬ Good R ε (Subtype.val : X → Plane) ⟨y, h⟩},
      ∃ i : {i : Fin (T m).card // ¬ Good (R + 4 * aLJ) ε x i}, x i.1 = y.1 := by
    rintro ⟨y, hyX, hyT, hbad⟩
    set i := (T m).equivFin ⟨y, hyT⟩ with hi
    have hxi : x i = y := by rw [hx]; simp [hi]
    refine ⟨⟨i, fun hg => hbad ?_⟩, hxi⟩
    exact good_of_good_trace hR X m (T m) (hT m) hyT hyX i hxi hg
  choose f hf using key
  have finj : Function.Injective f := fun a b e => Subtype.ext (by rw [← hf a, ← hf b, e])
  exact_mod_cast Nat.card_le_card_of_injective f finj

end LJ.Local
