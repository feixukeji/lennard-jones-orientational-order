import LJLow.Sys
import LJLow.Pack

/-!
# The particles in the interior of good patches

`Good x i` says that the particle `i` of the configuration `x` is separated from all other points, that its
interaction is bounded, and that a large neighbourhood is close to a patch of the crystal.  If all particles in
`R` are good for a configuration with the given labels, the assumptions for the variance bound hold.
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace LJ.Low

open LJ LJ.Local LowStatement

/-! ### Separated families -/

/-- A separated family has a bounded number of points in a ball. -/
lemma sep_ball {s : ℝ} (hs : 0 < s) (r : ℝ) : ∃ K : ℕ, ∀ {α : Type*} (T : Finset α) (φ : α → Plane) (z : Plane),
    (∀ a ∈ T, ∀ a' ∈ T, a ≠ a' → s ≤ ‖φ a - φ a'‖) → (∀ a ∈ T, ‖φ a - z‖ ≤ r) → T.card ≤ K := by
  classical
  have h1 : 0 < ENNReal.ofReal ((s / 2) ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨V, hV⟩ : ∃ V, V = volume (Metric.closedBall (0 : Plane) (r + s)) / ENNReal.ofReal ((s / 2) ^ 2) := ⟨_, rfl⟩
  have hVt : V ≠ ⊤ := by rw [hV]; exact ENNReal.div_ne_top measure_closedBall_lt_top.ne h1.ne'
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hVt
  refine ⟨K, fun {α} T φ z hsep hz => ?_⟩
  have inj : Set.InjOn φ T := fun a ha a' ha' h => by
    by_contra hne
    have := hsep a ha a' ha' hne
    rw [h, sub_self, norm_zero] at this; linarith
  rw [← Finset.card_image_of_injOn inj]
  have h2 := card_mul_le (T := T.image φ) (s := s / 2) (by positivity) (fun p hp p' hp' hne => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hp'
    have := hsep a ha a' ha' fun h => hne (by rw [h])
    linarith) (U := Metric.closedBall z (r + s)) (fun p hp y hy => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h3 : ‖y - φ a‖ ≤ s := by
      refine le_of_sq_le_sq ?_ hs.le
      rw [norm_two]; simp only [PiLp.sub_apply]
      have h4 := hy 0
      have h5 := hy 1
      nlinarith [h4.1, h4.2, h5.1, h5.2]
    calc ‖y - z‖ = ‖(y - φ a) + (φ a - z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ s + r := (norm_add_le _ _).trans (add_le_add h3 (hz a ha))
      _ = r + s := add_comm _ _)
  have h3 : volume (Metric.closedBall z (r + s)) = volume (Metric.closedBall (0 : Plane) (r + s)) :=
    Measure.addHaar_closedBall_center _ _ _
  rw [h3] at h2
  have h4 : (((T.image φ).card : ℕ) : ENNReal) ≤ V := by
    rw [hV]; exact ENNReal.le_div_iff_mul_le (Or.inl h1.ne') (Or.inl ENNReal.ofReal_ne_top) |>.mpr h2
  exact_mod_cast (h4.trans_lt hK).le

/-- The sum of the decay function over a separated family is bounded. -/
lemma sep_dcy {s : ℝ} (hs : 0 < s) {n : ℝ} (hn : 2 < n) : ∃ K : ℝ, 0 < K ∧ ∀ {α : Type*} (T : Finset α) (φ : α → Plane) (z : Plane),
    (∀ a ∈ T, ∀ a' ∈ T, a ≠ a' → s ≤ ‖φ a - φ a'‖) → ∑ a ∈ T, dcy n (z - φ a) ≤ K := by
  classical
  obtain ⟨K₁, hK₁, h1⟩ := exists_dcy_bound (ℓ := 1) one_pos hn
  obtain ⟨K₂, h2⟩ := sep_ball hs (2 / 3 * 1)
  refine ⟨2 ^ n * (K₂ + 1) * K₁, by positivity, fun {α} T φ z hsep => ?_⟩
  choose p hp using fun a => exists_near (ℓ := 1) one_pos (φ a)
  have h3 : ∀ a ∈ T, dcy n (z - φ a) ≤ 2 ^ n * dcy n (z - triPoint 1 (p a)) := fun a _ => by
    have h4 := dcy_shift (r := n) (by linarith) (triPoint 1 (p a) - φ a) (-(z - triPoint 1 (p a)))
    rw [dcy_neg] at h4
    have e : triPoint 1 (p a) - φ a - -(z - triPoint 1 (p a)) = z - φ a := by abel
    rw [e] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (dcy_pos _ _).le)
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    have := hp a
    rw [norm_sub_rev]; linarith
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_comp (fun q => dcy n (z - triPoint 1 q)) p]
  calc ∑ q ∈ T.image p, (T.filter fun a => p a = q).card • dcy n (z - triPoint 1 q)
      ≤ ∑ q ∈ T.image p, (K₂ + 1 : ℝ) * dcy n (z - triPoint 1 q) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (dcy_pos _ _).le
        have := h2 (T.filter fun a => p a = q) φ (triPoint 1 q) (fun a ha a' ha' hne =>
          hsep a (Finset.mem_filter.mp ha).1 a' (Finset.mem_filter.mp ha').1 hne) fun a ha => by
            have := hp a; rwa [(Finset.mem_filter.mp ha).2] at this
        have h4 : (((T.filter fun a => p a = q).card : ℕ) : ℝ) ≤ K₂ := by exact_mod_cast this
        linarith
    _ = (K₂ + 1 : ℝ) * ∑ q ∈ T.image p, dcy n (z - triPoint 1 q) := by rw [Finset.mul_sum]
    _ ≤ (K₂ + 1 : ℝ) * K₁ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ((summable_dcy one_pos hn z).sum_le_tsum _ fun q _ => (dcy_pos _ _).le).trans (h1 z)

/-- Sums over a map with small fibres. -/
lemma sum_fiber_le {α β : Type*} [DecidableEq β] {T : Finset α} {h : α → β} {K : ℕ} {G : β → ℝ}
    (hK : ∀ q ∈ T.image h, (T.filter fun a => h a = q).card ≤ K) (hG : ∀ q ∈ T.image h, 0 ≤ G q) :
    ∑ a ∈ T, G (h a) ≤ K * ∑ q ∈ T.image h, G q := by
  rw [Finset.sum_comp G h, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK q hq) (hG q hq)

/-! ### Cells -/

section
variable {N : ℕ} {ρ : ℝ}

lemma cell_dist {σ : Type*} {P : σ → Fin 2 → ℤ} (hρ : 0 < ρ) {u u' : σ → Plane} (hu : ∀ k, |cc ρ P u k| ≤ 1) (hu' : ∀ k, |cc ρ P u' k| ≤ 1)
    (k : σ × Fin 2) : |u k.1 k.2 - u' k.1 k.2| ≤ 2 * ρ := by
  have e : u k.1 k.2 - u' k.1 k.2 = ρ * (cc ρ P u k - cc ρ P u' k) := by unfold cc; field_simp; ring
  rw [e, abs_mul, abs_of_pos hρ]
  have : |cc ρ P u k - cc ρ P u' k| ≤ 2 := (abs_sub _ _).trans (by linarith [hu k, hu' k])
  nlinarith

lemma cell_dist' {σ : Type*} {P : σ → Fin 2 → ℤ} (hρ : 0 < ρ) {u u' : σ → Plane} (hu : ∀ k, |cc ρ P u k| ≤ 1) (hu' : ∀ k, |cc ρ P u' k| ≤ 1)
    (i : σ) : ‖u i - u' i‖ ≤ 3 * ρ :=
  Sys.norm_le_of_coord hρ.le fun a => by rw [PiLp.sub_apply]; exact cell_dist hρ hu hu' (i, a)

/-- The glued configuration has the given labels. -/
lemma cc_glue {R : Finset (Fin N)} {Q : Fin N × Fin 2 → ℤ} {u : R → Plane} {y : {i // i ∉ R} → Plane}
    (hu : ∀ k, |cc ρ (labs R Q) u k| ≤ 1) (hy : ∀ k, |cc ρ (labn R Q) y k| ≤ 1) (k : Fin N × Fin 2) :
    |cc ρ (unc Q) (glue R u y) k| ≤ 1 := by
  obtain ⟨i, a⟩ := k
  by_cases hi : i ∈ R
  · have := cc_glue_mem (ρ := ρ) Q u y (⟨i, hi⟩, a)
    simp only at this; rw [this]; exact hu _
  · have := cc_glue_not (ρ := ρ) Q u y (⟨i, hi⟩, a)
    simp only at this; rw [this]; exact hy _

lemma KK_glue {R : Finset (Fin N)} {Q : Fin N × Fin 2 → ℤ} {u : R → Plane} {y : {i // i ∉ R} → Plane}
    (hu : KU ρ (labs R Q) u) (hy : KU ρ (labn R Q) y) : KU ρ (unc Q) (glue R u y) := by
  rintro ⟨i, a⟩
  by_cases hi : i ∈ R
  · have := cc_glue_mem (ρ := ρ) Q u y (⟨i, hi⟩, a)
    simp only at this; rw [this]; exact hu _
  · have := cc_glue_not (ρ := ρ) Q u y (⟨i, hi⟩, a)
    simp only at this; rw [this]; exact hy _

end

namespace Sys
variable {N : ℕ} (A : Sys N)

/-- All points of the configuration are different. -/
def Inj (x : Fin N → Plane) : Prop := Function.Injective (A.pt x)

/-- Good particles. -/
def Good (n ℓ r₀ K₀ : ℝ) (L : ℕ) (Λ : Set Plane) (x : Fin N → Plane) (i : Fin N) : Prop :=
  (∀ j : A.J, j ≠ Sum.inl (i, 0) → 9 / 10 * ℓ ≤ ‖x i - A.pt x j‖) ∧
  (∀ T : Finset A.J, ∑ j ∈ T, dcy n (x i - A.pt x j) ≤ K₀) ∧
  Metric.closedBall (x i) r₀ ⊆ Λ ∧
  ∃ g : Plane, ‖g‖ = ℓ ∧ ∃ φ : ℤ × ℤ → Fin N, φ 0 = i ∧ ∀ v, Bx L v → ‖x (φ v) - (x i + lat g v)‖ ≤ ℓ / 1000

variable {A} {n ℓ r₀ K₀ ρ : ℝ} {L : ℕ} {Λ : Set Plane} {R : Finset (Fin N)} {Q : Fin N × Fin 2 → ℤ}
  {y : {i // i ∉ R} → Plane}

lemma pt_dist {x x' : Fin N → Plane} {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, ‖x i - x' i‖ ≤ d) (j : A.J) : ‖A.pt x j - A.pt x' j‖ ≤ d := by
  rcases j with ⟨i, k⟩ | p
  · rw [pt_inl, pt_inl, add_sub_add_right_eq_sub]; exact h i
  · rw [pt_inr, pt_inr, sub_self, norm_zero]; exact hd

/-- Good particles satisfy the assumptions used for the energy. -/
lemma rl_of_good (hn : 0 < n) (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hρℓ : ρ ≤ ℓ / 2000)
    (hR : ∀ i ∈ R, ∃ x, KU ρ (unc Q) x ∧ A.Good n ℓ r₀ K₀ L Λ x i) (hy : ∀ k, |cc ρ (labn R Q) y k| ≤ 1) :
    A.Rl n ℓ ρ ((1 + ℓ) ^ n * K₀) R (labs R Q) y := by
  have key : ∀ u : R → Plane, (∀ k, |cc ρ (labs R Q) u k| ≤ 1) → ∀ x, KU ρ (unc Q) x → ∀ (i : R) (j : A.J),
      ‖(u i - A.pt (glue R u y) j) - (x i - A.pt x j)‖ ≤ 6 * ρ := fun u hu x hx i j => by
    have h1 : ∀ i, ‖glue R u y i - x i‖ ≤ 3 * ρ := cell_dist' hρ (cc_glue hu hy) fun k => (hx k).le
    have h2 := pt_dist (A := A) (by positivity) h1 j
    have h3 := h1 i
    rw [glue_mem] at h3
    have e : (u i - A.pt (glue R u y) j) - (x i - A.pt x j) = (u i - x i) - (A.pt (glue R u y) j - A.pt x j) := by abel
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  constructor
  · intro u hu i j hj
    obtain ⟨x, hx, hg⟩ := hR i i.2
    have h1 := key u hu x hx i j
    have h2 := hg.1 j hj
    have h3 := norm_sub_norm_le (x i - A.pt x j) (u i - A.pt (glue R u y) j)
    rw [norm_sub_rev (x i - A.pt x j)] at h3
    linarith
  · intro u hu i T
    obtain ⟨x, hx, hg⟩ := hR i i.2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg.2.1 T) (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := key u hu x hx i j
    have h4 := dcy_shift hn.le ((u i - A.pt (glue R u y) j) - (x i - A.pt x j)) (-(x i - A.pt x j))
    rw [dcy_neg, show (u i - A.pt (glue R u y) j) - (x i - A.pt x j) - -(x i - A.pt x j) = u i - A.pt (glue R u y) j by abel] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (dcy_pos _ _).le)
    exact Real.rpow_le_rpow (by positivity) (by linarith) hn.le

end Sys

end LJ.Low