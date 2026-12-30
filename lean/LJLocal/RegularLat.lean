import LJLocal.PointLat
import LJLocal.Defects

/-!
# A configuration in which every point is regular at all scales is a lattice
-/

open Set

namespace LJ.Local

open LJ
open OAI.SharpPlanar (hexNat firstShell firstShell_iff)

lemma HexAt.injective' {κ : Type*} {y : κ → Plane} {i : κ} {ν : Fin 6 → κ}
    (h : HexAt (1 / 50) y i ν) : Function.Injective ν := by
  have ha := aLJ_pos
  obtain ⟨Q, hQ⟩ := h.near_frame
  intro k l hkl
  have h1 := hQ k
  have h2 := hQ l
  rw [← hkl] at h2
  have h3 : ‖ev (eu k - eu l)‖ < aLJ := by
    have e : Q (ev (eu k - eu l)) = (y (ν k) - y i - Q (ev (eu l))) -
        (y (ν k) - y i - Q (ev (eu k))) := by
      rw [show ev (eu k - eu l) = ev (eu k) - ev (eu l) from (triPoint_sub aLJ _ _).symm, map_sub]
      abel
    rw [← Q.norm_map, e]
    refine (norm_sub_le _ _).trans_lt ?_
    linarith
  have h4 : eu k - eu l = 0 := by
    by_contra hne
    have := norm_triPoint_ge aLJ_pos ⟨eu k - eu l, hne⟩
    exact absurd h3 (not_lt.mpr this)
  exact (by decide : ∀ k l : Fin 6, eu k - eu l = 0 → k = l) k l h4

/-- Finitely many lattice lengths are relevant: if `r` is approximated by lattice lengths, it is
one. -/
lemma exists_length {r : ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ p : ℤ × ℤ, |r - ‖ev p‖| ≤ ε) :
    ∃ p, r = ‖ev p‖ := by
  classical
  by_contra hcon
  push Not at hcon
  have hfin : {p : ℤ × ℤ | triPoint aLJ p + 0 ∈ Metric.closedBall (0 : Plane) (r + 1)}.Finite :=
    finite_lattice aLJ_pos Metric.isBounded_closedBall 0
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℤ × ℤ, ε ≤ |r - ‖ev p‖| := by
    have hne' : (insert (1 : ℝ) (hfin.toFinset.image fun p => |r - ‖ev p‖|)).Nonempty :=
      Finset.insert_nonempty _ _
    refine ⟨(insert (1 : ℝ) (hfin.toFinset.image fun p => |r - ‖ev p‖|)).min' hne', ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact one_pos
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
        exact abs_pos.mpr (sub_ne_zero.mpr (hcon p))
    · intro p
      by_cases hp : ‖ev p‖ ≤ r + 1
      · refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_))
        rw [hfin.mem_toFinset, mem_setOf_eq, add_zero, mem_closedBall_zero_iff]
        exact hp
      · refine (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans ?_
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith [not_le.mp hp]
  obtain ⟨p, hp⟩ := h (ε / 2) (by positivity)
  linarith [hε' p]

/-- If every point is `(R, ε)`-regular for all `R` and `ε`, the configuration is a lattice. -/
theorem lattice_of_regular {κ : Type*} [Nonempty κ] {y : κ → Plane} (hy : Function.Injective y)
    (hloc : ∀ r : ℝ, (range y ∩ Metric.closedBall 0 r).Finite)
    (h : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ i, Good R ε y i) :
    ∃ θ u, range y = (latConf θ u).1 := by
  classical
  have ha := aLJ_pos
  suffices ∃ θ u, (⟨range y, hloc⟩ : Config) = latConf θ u by
    obtain ⟨θ, u, e⟩ := this
    exact ⟨θ, u, congrArg Subtype.val e⟩
  refine eq_latConf ⟨range y, hloc⟩ (range_nonempty y) ?_ ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine exists_length fun ε hε => ?_
    obtain ⟨Q, π, h1, h2⟩ := h (‖y j - y i‖ + 1) ε (by positivity) hε i
    obtain ⟨p, hp, rfl⟩ := h2 j (by linarith)
    refine ⟨p, ?_⟩
    have h3 := (abs_norm_sub_norm_le _ _).trans ((h1 p hp).trans (min_le_left _ _))
    rwa [Q.norm_map] at h3
  · rintro _ ⟨i, rfl⟩
    obtain ⟨ν, hν⟩ := hexagonal_of_good le_rfl le_rfl
      (h (1.3 * aLJ) (aLJ / 201) (by positivity) (by positivity) i)
    have e : {z ∈ range y | ‖z - y i‖ ≤ 1.2 * aLJ} =
        ((insert i (Finset.univ.image ν)).image y : Finset Plane) := by
      ext z
      rw [Finset.mem_coe, Finset.mem_image, mem_setOf_eq]
      constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩
        refine ⟨j, ?_, rfl⟩
        rw [Finset.mem_insert, Finset.mem_image]
        by_cases hji : j = i
        · exact Or.inl hji
        · obtain ⟨k, hk⟩ := hν.cover j hji (by linarith)
          exact Or.inr ⟨k, Finset.mem_univ _, hk⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨j, rfl⟩, ?_⟩
        rw [Finset.mem_insert, Finset.mem_image] at hj
        rcases hj with rfl | ⟨k, -, rfl⟩
        · rw [sub_self, norm_zero]; positivity
        · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
          have := (abs_le.mp (hν.len k)).2
          nlinarith [pow_pos ha 2]
    change ncard {z ∈ range y | ‖z - y i‖ ≤ 1.2 * aLJ} = 7
    rw [e, ncard_coe_finset, Finset.card_image_of_injective _ hy, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ hν.injective']
    · simp
    · rw [Finset.mem_image]
      rintro ⟨k, -, hk⟩
      exact hν.ne k hk

end LJ.Local
