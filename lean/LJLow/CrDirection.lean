import LJLow.CrEnergy
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Admissible coordinate directions for the integration by parts -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LJ.Low
open LJ LowStatement

abbrev Mob (N : ℕ) := Fin N → Plane
abbrev Coord (N : ℕ) := Fin N × Fin 2

variable {N : ℕ} {m n ℓ : ℝ} {S : Finset Site} {F : Mob N → Mob N} {x : Mob N}

noncomputable def dirVec (j : Coord N) : Mob N :=
  Pi.single j.1 (EuclideanSpace.single j.2 (1 : ℝ))

noncomputable def entry (j : Coord N) : Mob N →L[ℝ] ℝ :=
  (EuclideanSpace.proj j.2).comp (ContinuousLinearMap.proj j.1)

lemma entry_eq (j : Coord N) (x : Mob N) : entry j x = x j.1 j.2 := rfl

lemma sum_dirVec (u : Mob N) : ∑ j : Coord N, entry j u • dirVec j = u := by
  funext i
  rw [Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_eq_single i]
  · ext a
    fin_cases a <;> simp [entry_eq, dirVec]
  · intro k _ hk
    simp [dirVec, Pi.single_eq_of_ne (Ne.symm hk)]
  · simp

lemma lin_dirVec (u : Mob N) (A : Mob N →L[ℝ] ℝ) :
    ∑ j : Coord N, entry j u * A (dirVec j) = A u := by
  have h := congrArg A (sum_dirVec u)
  simpa only [map_sum, map_smul, smul_eq_mul] using h

lemma divg_eq (F : Mob N → Mob N) (x : Mob N) :
    divg F x = ∑ j : Coord N, entry j (fderiv ℝ F x (dirVec j)) := by
  rw [Fintype.sum_prod_type]; rfl

lemma divg_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (divg F) := by
  simp_rw [funext (divg_eq F)]
  have hf : ContDiff ℝ ∞ (fderiv ℝ F) := h.fderiv_right (by simp)
  exact ContDiff.sum fun j _ => (entry j).contDiff.comp (hf.clm_apply contDiff_const)

lemma crA_smooth {H : Mob N → ℝ} (β : ℝ) (hH : ContDiff ℝ ∞ H) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (crA β H F) :=
  (contDiff_const.mul ((hH.fderiv_right (m := ∞) (by simp)).clm_apply hF)).sub (divg_smooth hF)

lemma compact_confs (hℓ : 0 < ℓ) (S : Finset Site) (N : ℕ) :
    IsCompact (confs (voronoiUnion ℓ S) N) := by
  rw [confs_eq_pi]
  exact isCompact_univ_pi fun _ => Metric.isCompact_of_isClosed_isBounded (isClosed_voronoiUnion S) (voronoiUnion_bounded hℓ S)

lemma support_wall (hF : SmoothField ℓ S F) (j : Coord N)
    (hx : x ∈ tsupport (fun y => entry j (F y))) (p : Site) (hp : p ∉ S) :
    2 * ℓ ≤ ‖x j.1 - triPoint ℓ p‖ := by
  refine (closure_minimal ?_ (isClosed_le continuous_const
    (show Continuous (fun y : Mob N => ‖y j.1 - triPoint ℓ p‖) by fun_prop))) hx
  intro y hy
  change 2 * ℓ ≤ ‖y j.1 - triPoint ℓ p‖
  exact le_of_not_gt fun h => hy (by change entry j (F y) = 0; rw [entry_eq, hF.wall y _ p hp h]; rfl)

lemma support_pair (hF : SmoothField ℓ S F) (j : Coord N)
    (hx : x ∈ tsupport (fun y => entry j (F y))) (k : Fin N) (hk : j.1 ≠ k) :
    8 / 10 * ℓ ≤ ‖x j.1 - x k‖ := by
  refine (closure_minimal ?_ (isClosed_le continuous_const
    (show Continuous (fun y : Mob N => ‖y j.1 - y k‖) by fun_prop))) hx
  intro y hy
  change 8 / 10 * ℓ ≤ ‖y j.1 - y k‖
  exact le_of_not_gt fun h => hy (by change entry j (F y) = 0; rw [entry_eq, hF.pair y _ _ hk h]; rfl)

lemma moving_conf (hℓ : 0 < ℓ) (hF : SmoothField ℓ S F) (j : Coord N)
    (hx : x ∈ tsupport (fun y => entry j (F y))) {t : ℝ}
    (hd : ‖x - (x + t • dirVec j)‖ < ℓ / 10) :
    x + t • dirVec j ∈ confs (voronoiUnion ℓ S) N ↔ x ∈ confs (voronoiUnion ℓ S) N := by
  have hv : ∀ z : Plane, ‖x j.1 - z‖ < ℓ / 10 → z ∈ voronoiUnion ℓ S := by
    intro z hz
    obtain ⟨p,hp⟩ := exists_voronoi hℓ z
    refine (mem_voronoiUnion S).mpr ⟨p, ?_, hp⟩
    by_contra h
    linarith [support_wall hF j hx p h, voronoi_dist hℓ hp,
      norm_sub_le_norm_sub_add_norm_sub (x j.1) z (triPoint ℓ p)]
  have he : ∀ k, k ≠ j.1 → (x + t • dirVec j) k = x k := by
    intro k hk; simp [dirVec, Pi.single_eq_of_ne hk]
  constructor
  · intro h k
    by_cases hk : k = j.1
    · rw [hk]; exact hv _ (by simpa using (show 0 < ℓ/10 by positivity))
    · exact he k hk ▸ h k
  · intro h k
    by_cases hk : k = j.1
    · rw [hk]; exact hv _ ((norm_le_pi_norm _ j.1).trans_lt hd)
    · rw [he k hk]; exact h k

/-- A displacement whose moving particles avoid close pairs leaves the
singular part literally constant for small parameter changes. -/
lemma core_constant (m n : ℝ) (hℓ : 0 < ℓ) {u : Mob N}
    (hu : ∀ i k : Fin N, ‖x i - x k‖ < 8 / 10 * ℓ → u i = u k) {t : ℝ}
    (hd : ‖x - (x + t • u)‖ < ℓ / 10) :
    coreEnergy m n ℓ (x + t • u) = coreEnergy m n ℓ x := by
  unfold coreEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : ‖x i - x k‖ < 8 / 10 * ℓ
  · simp only [Pi.add_apply, Pi.smul_apply, hu i k h, add_sub_add_right_eq_sub]
  · have he := norm_sub_le_norm_sub_add_norm_sub (x i) ((x + t • u) i) (x k)
    have he' := norm_sub_le_norm_sub_add_norm_sub ((x + t • u) i) ((x + t • u) k) (x k)
    rw [norm_sub_rev ((x + t • u) k) (x k)] at he'
    have h1 : ∀ a, ‖x a - (x + t • u) a‖ < ℓ / 10 := fun a => (norm_le_pi_norm _ a).trans_lt hd
    rw [softPair_eq m n hℓ (by linarith [h1 i,h1 k] : ℓ/4 ≤ ‖(x + t • u) i - (x + t • u) k‖),
      softPair_eq m n hℓ (by linarith : ℓ/4 ≤ ‖x i - x k‖), sub_self, sub_self]

lemma move_small (hℓ : 0 < ℓ) (x u : Mob N) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖x - (x + t • u)‖ < ℓ / 10 := by
  have h : Continuous fun t : ℝ => ‖x - (x + t • u)‖ := by fun_prop
  exact (h.tendsto 0).eventually (gt_mem_nhds (by simp; positivity))

lemma support_direction (hF : SmoothField ℓ S F) (j : Coord N)
    (hx : x ∈ tsupport (fun y => entry j (F y))) :
    ∀ i k : Fin N, ‖x i - x k‖ < 8 / 10 * ℓ → dirVec j i = dirVec j k := by
  intro i k h
  by_cases hi : i = j.1
  · subst i
    by_cases hk : j.1 = k
    · rw [hk]
    · exact ((support_pair hF j hx k hk).not_gt h).elim
  by_cases hk : k = j.1
  · subst k
    rw [norm_sub_rev] at h
    exact ((support_pair hF j hx i (Ne.symm hi)).not_gt h).elim
  simp [dirVec, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hk]

end LJ.Low
