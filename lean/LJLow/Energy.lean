import LJLow.Quad
import LJLow.Struct

/-!
# The energy of a square near a lattice frame

If the points of `X` in the inner part of a square are small displacements of the sites of a lattice of
spacing `ℓ`, then the energy of the square is at least half of the quadratic form of the displacements, up
to a small error.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped Real

namespace LJ.Low

open LJ LJ.Gen
open OAI.SharpPlanar (b Node)

namespace Ker

variable {G : Ker}

/-- The lattice sums of `G` vanish. -/
lemma Rapid.lat_zero (hr : G.Rapid) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hdual : ∀ ξ, (∃ j : Node, ℓ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 = j.val) → G.k ξ = 0) (h0 : G.k 0 = 0) (x : Plane) :
    HasSum (fun p : ℤ × ℤ => G.F (x - triPoint ℓ p)) 0 := by
  obtain ⟨C, hC, h3⟩ := hr 3
  have h2 := G.poisson hℓ (r := 3) (D := C) (by norm_num) (fun y => by
    have := (h3 y).1; norm_num at this; exact this) hdual x
  rwa [h0, mul_zero] at h2

/-- The Fourier part near a lattice configuration, pointwise. -/
lemma Rapid.near_lat (hr : G.Rapid) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hdual : ∀ ξ, (∃ j : Node, ℓ ^ 2 * b ^ 2 * ‖ξ‖ ^ 2 = j.val) → G.k ξ = 0) (h0 : G.k 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t ω : ℝ), 0 ≤ t → 0 ≤ ω → ω ≤ 1 → ∀ {κ : Type} [Fintype κ] {z : κ → Site},
      Function.Injective z → ∀ η : κ → Plane, (∀ v, ‖η v‖ ≤ ω) → ∀ (x x' : Plane) (W : Finset Plane),
      (∀ y ∈ W, t ≤ ‖x' - y‖) → (∀ u, (∀ v, z v ≠ u) → t ≤ ‖x - triPoint ℓ u‖) →
      |∑ v, G.dF (x - triPoint ℓ (z v)) (η v)| ≤ C * ω ∧
      |∑ v, G.F (x - (triPoint ℓ (z v) + η v)) + ∑ y ∈ W, G.F (x' - y) +
        ∑ v, G.dF (x - triPoint ℓ (z v)) (η v)| ≤ C * (ω ^ 2 + ((1 + t) ^ 60)⁻¹ * (1 + W.card)) := by
  classical
  obtain ⟨C, hC, h⟩ := hr 63
  obtain ⟨K, hK, hKb⟩ := exists_dcy_bound hℓ (r := 3) (by norm_num)
  refine ⟨C * K + C, by positivity, fun t ω ht hω hω1 κ _ z hz η hη x x' W hW hfar => ?_⟩
  have hcast : ((63 : ℕ) : ℝ) = 63 := by norm_num
  have h63 : ∀ y : Plane, dcy (63 : ℕ) y ≤ dcy 3 y := fun y => dcy_mono (by norm_num) y
  -- sums over the labelled sites
  have hsum : ∑ v, dcy 3 (x - triPoint ℓ (z v)) ≤ K := by
    refine le_trans ?_ (hKb x)
    have h1 := (summable_dcy hℓ (r := 3) (by norm_num) x).sum_le_tsum (Finset.univ.image z)
      fun _ _ => (dcy_pos _ _).le
    rwa [Finset.sum_image fun a _ b _ hab => hz hab] at h1
  have hfarb : ∀ y : Plane, t ≤ ‖y‖ → |G.F y| ≤ C * (((1 + t) ^ 60)⁻¹ * dcy 3 y) := fun y hy => by
    refine ((h y).1).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have a2 := dcy_far (r := (63 : ℕ)) (s := 3) (by norm_num) ht hy
    have a3 : (1 + t) ^ (-(((63 : ℕ) : ℝ) - 3)) = ((1 + t) ^ 60)⁻¹ := by
      rw [show -(((63 : ℕ) : ℝ) - 3) = -((60 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
    rwa [a3] at a2
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v, |G.dF (x - triPoint ℓ (z v)) (η v)| ≤ ∑ v, C * ω * dcy 3 (x - triPoint ℓ (z v)) := by
          refine Finset.sum_le_sum fun v _ => ((h _).2.1 _).trans ?_
          have a1 := h63 (x - triPoint ℓ (z v))
          have a2 := hη v
          have a3 := dcy_pos (63 : ℕ) (x - triPoint ℓ (z v))
          have a4 := (dcy_pos 3 (x - triPoint ℓ (z v))).le
          calc C * dcy (63 : ℕ) (x - triPoint ℓ (z v)) * ‖η v‖ ≤ C * dcy 3 (x - triPoint ℓ (z v)) * ω := by gcongr
            _ = _ := by ring
      _ = C * ω * ∑ v, dcy 3 (x - triPoint ℓ (z v)) := by rw [Finset.mul_sum]
      _ ≤ C * ω * K := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hC hω]
  · -- the first order term
    have e1 : |∑ v, (G.F (x - (triPoint ℓ (z v) + η v)) - G.F (x - triPoint ℓ (z v)) +
        G.dF (x - triPoint ℓ (z v)) (η v))| ≤ C * K * ω ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ v, C * ω ^ 2 * dcy 3 (x - triPoint ℓ (z v)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have a := (h (x - triPoint ℓ (z v))).2.2 (-η v) (by rw [norm_neg]; exact (hη v).trans hω1)
            have b1 : G.dF (x - triPoint ℓ (z v)) (-η v) = -G.dF (x - triPoint ℓ (z v)) (η v) := by
              have := G.dF_smul (x - triPoint ℓ (z v)) (η v) (-1)
              rwa [neg_one_smul, neg_one_mul] at this
            rw [b1, norm_neg, sub_neg_eq_add] at a
            rw [show x - (triPoint ℓ (z v) + η v) = x - triPoint ℓ (z v) + -η v by abel]
            refine a.trans ?_
            have a1 := h63 (x - triPoint ℓ (z v))
            have a2 := hη v
            have a3 := dcy_pos (63 : ℕ) (x - triPoint ℓ (z v))
            have a4 := (dcy_pos 3 (x - triPoint ℓ (z v))).le
            calc C * dcy (63 : ℕ) (x - triPoint ℓ (z v)) * ‖η v‖ ^ 2 ≤
                  C * dcy 3 (x - triPoint ℓ (z v)) * ω ^ 2 := by gcongr
              _ = _ := by ring
        _ = C * ω ^ 2 * ∑ v, dcy 3 (x - triPoint ℓ (z v)) := by rw [Finset.mul_sum]
        _ ≤ C * ω ^ 2 * K := by gcongr
        _ = _ := by ring
    -- the lattice sum
    have e2 : |∑ v, G.F (x - triPoint ℓ (z v))| ≤ C * K * ((1 + t) ^ 60)⁻¹ := by
      have s1 := hr.lat_zero hℓ hdual h0 x
      have s2 : HasSum (fun u : ℤ × ℤ => if u ∈ Finset.univ.image z then G.F (x - triPoint ℓ u) else 0)
          (∑ u ∈ Finset.univ.image z, G.F (x - triPoint ℓ u)) := by
        have : HasSum (fun u : ℤ × ℤ => if u ∈ Finset.univ.image z then G.F (x - triPoint ℓ u) else 0)
            (∑ u ∈ Finset.univ.image z, (if u ∈ Finset.univ.image z then G.F (x - triPoint ℓ u) else 0)) :=
          hasSum_sum_of_ne_finset_zero fun u hu => ite_eq_right hu
        have e : ∑ u ∈ Finset.univ.image z, (if u ∈ Finset.univ.image z then G.F (x - triPoint ℓ u) else 0) =
            ∑ u ∈ Finset.univ.image z, G.F (x - triPoint ℓ u) :=
          Finset.sum_congr rfl fun u hu => ite_eq_left hu
        rwa [e] at this
      rw [Finset.sum_image fun a _ b _ hab => hz hab] at s2
      have s3 := s1.sub s2
      rw [zero_sub] at s3
      have s4 := (summable_dcy hℓ (r := 3) (by norm_num) x).mul_left (C * ((1 + t) ^ 60)⁻¹)
      have s5 : ∀ u : ℤ × ℤ, ‖G.F (x - triPoint ℓ u) - (if u ∈ Finset.univ.image z then
          G.F (x - triPoint ℓ u) else 0)‖ ≤ C * ((1 + t) ^ 60)⁻¹ * dcy 3 (x - triPoint ℓ u) := fun u => by
        have d0 := dcy_pos 3 (x - triPoint ℓ u)
        by_cases hu : u ∈ Finset.univ.image z
        · rw [ite_eq_left hu, sub_self, norm_zero]; positivity
        · rw [ite_eq_right hu, sub_zero, Real.norm_eq_abs, mul_assoc]
          exact hfarb _ (hfar u fun v hv => hu (hv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have s6 := tsum_of_norm_bounded s4.hasSum s5
      rw [s3.tsum_eq, norm_neg, Real.norm_eq_abs, tsum_mul_left] at s6
      refine s6.trans ?_
      calc C * ((1 + t) ^ 60)⁻¹ * ∑' u : ℤ × ℤ, dcy 3 (x - triPoint ℓ u) ≤ C * ((1 + t) ^ 60)⁻¹ * K := by
            gcongr; exact hKb x
        _ = _ := by ring
    -- the other points
    have e3 : |∑ y ∈ W, G.F (x' - y)| ≤ C * ((1 + t) ^ 60)⁻¹ * W.card := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _y ∈ W, C * ((1 + t) ^ 60)⁻¹ := by
            refine Finset.sum_le_sum fun y hy => (hfarb _ (hW y hy)).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ hC
            exact mul_le_of_le_one_right (by positivity) (dcy_le_one (by norm_num) _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have e4 : ∑ v, G.F (x - (triPoint ℓ (z v) + η v)) + ∑ y ∈ W, G.F (x' - y) +
        ∑ v, G.dF (x - triPoint ℓ (z v)) (η v) =
        ∑ v, (G.F (x - (triPoint ℓ (z v) + η v)) - G.F (x - triPoint ℓ (z v)) +
          G.dF (x - triPoint ℓ (z v)) (η v)) + ∑ v, G.F (x - triPoint ℓ (z v)) + ∑ y ∈ W, G.F (x' - y) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    rw [e4]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3).trans ?_)
    have p1 : 0 ≤ ((1 + t) ^ 60)⁻¹ := by positivity
    have p2 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    have p3 : 0 ≤ C * K := by positivity
    have q1 : 0 ≤ C * ω ^ 2 := by positivity
    have q2 : 0 ≤ C * K * (((1 + t) ^ 60)⁻¹ * W.card) := by positivity
    have q3 : 0 ≤ C * ((1 + t) ^ 60)⁻¹ := by positivity
    have e5 : (C * K + C) * (ω ^ 2 + ((1 + t) ^ 60)⁻¹ * (1 + W.card)) =
        C * K * ω ^ 2 + C * K * ((1 + t) ^ 60)⁻¹ + C * ((1 + t) ^ 60)⁻¹ * W.card +
          (C * ω ^ 2 + C * K * (((1 + t) ^ 60)⁻¹ * W.card) + C * ((1 + t) ^ 60)⁻¹) := by ring
    rw [e5]; linarith

end Ker

namespace SPair

variable {m n ℓ : ℝ} (S : SPair m n ℓ)

/-- The pair terms near a lattice configuration. -/
lemma pairs_low (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) (J : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ω : ℝ, 0 ≤ ω → 2 * ω ≤ ℓ / 4 → ∀ (p : Plane) (O : Plane ≃ₗᵢ[ℝ] Plane) {κ : Type} [Fintype κ]
      {z : κ → Site}, Function.Injective z → ∀ η : κ → Plane, (∀ v, ‖η v‖ ≤ ω) → ∀ X : Finset Plane,
      Function.Injective (fun v => p + O (triPoint ℓ (z v) + η v)) →
      (∀ v, p + O (triPoint ℓ (z v) + η v) ∈ X) →
      S.pf J z η - C * ω ^ 3 * Fintype.card κ ≤ ∑ q ∈ X.offDiag, S.w (q.1 - q.2) := by
  classical
  obtain ⟨C, hC, h⟩ := S.w_taylor' hn hm hℓ
  obtain ⟨K, hK, hKb⟩ := exists_dcy_bound hℓ (r := 3) (by norm_num)
  set J' := max J 0 with hJ'
  have hJ0 : 0 ≤ J' := le_max_right _ _
  refine ⟨8 * C * (1 + J') ^ 3 * K, by positivity, fun ω hω hωℓ p O κ _ z hz η hη X hP hPX => ?_⟩
  set P : κ → Plane := fun v => p + O (triPoint ℓ (z v) + η v) with hPd
  -- the pairs of the labelled points
  have h1 : ∑ q ∈ (Finset.univ : Finset κ).offDiag, S.w (P q.1 - P q.2) ≤ ∑ q ∈ X.offDiag, S.w (q.1 - q.2) := by
    have hinj : Function.Injective fun q : κ × κ => (P q.1, P q.2) := fun a b hab =>
      Prod.ext (hP (congrArg Prod.fst hab)) (hP (congrArg Prod.snd hab))
    have e : ∑ q ∈ (Finset.univ : Finset κ).offDiag, S.w (P q.1 - P q.2) =
        ∑ q ∈ ((Finset.univ : Finset κ).offDiag).image fun q : κ × κ => (P q.1, P q.2), S.w (q.1 - q.2) := by
      rw [Finset.sum_image fun a _ b _ hab => hinj hab]
    rw [e]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q hq _ =>
      S.w_nonneg (sub_ne_zero.mpr (Finset.mem_offDiag.mp hq).2.2)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_offDiag.mpr ⟨hPX _, hPX _, fun h' => (Finset.mem_offDiag.mp ha).2.2 (hP h')⟩
  refine le_trans ?_ h1
  -- one pair
  have h2 : ∀ v w, v ≠ w → 1 / 2 * bf (S.QJ J (z v - z w)) (η v - η w) (η v - η w) -
      8 * C * ω ^ 3 * ((1 + J') ^ 3 * dcy 3 (triPoint ℓ (z v) - triPoint ℓ (z w))) ≤ S.w (P v - P w) := by
    intro v w hvw
    have hzz : z v - z w ≠ 0 := sub_ne_zero.mpr fun h' => hvw (hz h')
    have e1 : P v - P w = O (triPoint ℓ (z v - z w) + (η v - η w)) := by
      rw [hPd]; dsimp only
      rw [add_sub_add_left_eq_sub, ← map_sub, triPoint_sub']; congr 1; abel
    have hd : ‖η v - η w‖ ≤ 2 * ω := (norm_sub_le _ _).trans (by linarith [hη v, hη w])
    have dpos := dcy_pos 3 (triPoint ℓ (z v) - triPoint ℓ (z w))
    by_cases hJ : ‖triPoint ℓ (z v - z w)‖ ≤ J
    · have h3 := (abs_le.mp (h (z v - z w) (η v - η w) hzz (hd.trans hωℓ))).1
      have e2 : S.QJ J (z v - z w) = S.Q (triPoint ℓ (z v - z w)) := by unfold QJ; rw [ite_eq_left hJ]
      rw [e1, S.w_isometry, e2]
      have h4 : C * ‖η v - η w‖ ^ 3 ≤ 8 * C * ω ^ 3 := by
        calc C * ‖η v - η w‖ ^ 3 ≤ C * (2 * ω) ^ 3 := by gcongr
          _ = _ := by ring
      have h5 : 1 ≤ (1 + J') ^ 3 * dcy 3 (triPoint ℓ (z v) - triPoint ℓ (z w)) := by
        rw [← triPoint_sub']
        unfold dcy
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast,
          ← div_eq_mul_inv, one_le_div (by positivity)]
        have : J ≤ J' := le_max_left _ _
        gcongr; exact hJ.trans this
      have h6 : 0 ≤ 8 * C * ω ^ 3 := by positivity
      have h7 := le_mul_of_one_le_right h6 h5
      linarith
    · have e2 : S.QJ J (z v - z w) = 0 := by unfold QJ; rw [ite_eq_right hJ]
      have h3 : 0 ≤ S.w (P v - P w) := S.w_nonneg (sub_ne_zero.mpr fun h' => hvw (hP h'))
      have h4 : bf (0 : Matrix (Fin 2) (Fin 2) ℝ) (η v - η w) (η v - η w) = 0 := by simp [bf]
      rw [e2, h4, mul_zero, zero_sub]
      have : 0 ≤ 8 * C * ω ^ 3 * ((1 + J') ^ 3 * dcy 3 (triPoint ℓ (z v) - triPoint ℓ (z w))) := by positivity
      linarith
  have h3 : ∑ q ∈ (Finset.univ : Finset κ).offDiag, (1 / 2 * bf (S.QJ J (z q.1 - z q.2)) (η q.1 - η q.2) (η q.1 - η q.2) -
      8 * C * ω ^ 3 * ((1 + J') ^ 3 * dcy 3 (triPoint ℓ (z q.1) - triPoint ℓ (z q.2)))) ≤
        ∑ q ∈ (Finset.univ : Finset κ).offDiag, S.w (P q.1 - P q.2) :=
    Finset.sum_le_sum fun q hq => h2 q.1 q.2 (Finset.mem_offDiag.mp hq).2.2
  refine le_trans ?_ h3
  rw [Finset.sum_sub_distrib]
  -- the main term
  have h4 : ∑ q ∈ (Finset.univ : Finset κ).offDiag, 1 / 2 * bf (S.QJ J (z q.1 - z q.2)) (η q.1 - η q.2) (η q.1 - η q.2) =
      S.pf J z η := by
    unfold pf
    rw [← Finset.mul_sum]
    congr 1
    rw [← Fintype.sum_prod_type' (f := fun v w => bf (S.QJ J (z v - z w)) (η v - η w) (η v - η w))]
    refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
    have : q.1 = q.2 := by
      by_contra hne
      exact hq (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
    rw [this, sub_self (η q.2)]; simp [bf]
  have h5 : ∑ q ∈ (Finset.univ : Finset κ).offDiag,
      8 * C * ω ^ 3 * ((1 + J') ^ 3 * dcy 3 (triPoint ℓ (z q.1) - triPoint ℓ (z q.2))) ≤
        8 * C * (1 + J') ^ 3 * K * ω ^ 3 * Fintype.card κ := by
    calc _ ≤ ∑ q : κ × κ, 8 * C * ω ^ 3 * ((1 + J') ^ 3 * dcy 3 (triPoint ℓ (z q.1) - triPoint ℓ (z q.2))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => by
            have := dcy_pos 3 (triPoint ℓ (z q.1) - triPoint ℓ (z q.2)); positivity
      _ = ∑ v, 8 * C * ω ^ 3 * (1 + J') ^ 3 * ∑ w, dcy 3 (triPoint ℓ (z v) - triPoint ℓ (z w)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ∑ _v : κ, 8 * C * ω ^ 3 * (1 + J') ^ 3 * K := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine le_trans ?_ (hKb (triPoint ℓ (z v)))
          have h1 := (summable_dcy hℓ (r := 3) (by norm_num) (triPoint ℓ (z v))).sum_le_tsum (Finset.univ.image z)
            fun _ _ => (dcy_pos _ _).le
          rwa [Finset.sum_image fun a _ b _ hab => hz hab] at h1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [h4]; linarith

/-- The positions of the inner square in the coordinates of a frame. -/
def dom (q p : Plane) (O : Plane ≃ₗᵢ[ℝ] Plane) (b : ℝ) : Set Plane := {x | p + O x ∈ Sqi q (b ^ 2) (9 * b)}

omit S in
lemma measurableSet_dom (q p : Plane) (O : Plane ≃ₗᵢ[ℝ] Plane) (b : ℝ) : MeasurableSet (dom q p O b) :=
  ((isClosed_Sqi q (b ^ 2) (9 * b)).preimage (by fun_prop : Continuous fun x => p + O x)).measurableSet

/-- **The energy near a lattice frame.** -/
theorem energy_low (hn : 2 < n) (hm : n < m) (hℓ : 0 < ℓ) {G : Ker} (hr : G.Rapid)
    (hG : ∀ ξ, G.k ξ ^ 2 ≤ S.K.k ξ) (hG0 : G.k 0 = 0) (J : ℝ) : ∃ C b₁ : ℝ, 0 ≤ C ∧ 1 ≤ b₁ ∧ ∀ b, b₁ ≤ b →
    ∀ (q p : Plane) (O : Plane ≃ₗᵢ[ℝ] Plane) {κ : Type} [Fintype κ] [DecidableEq κ] {z : κ → Site},
      Function.Injective z → ∀ η : κ → Plane, (∀ v, ‖η v‖ ≤ 2 * (b ^ 23)⁻¹) → ∀ X : Finset Plane,
      Function.Injective (fun v => p + O (triPoint ℓ (z v) + η v)) →
      (∀ v, p + O (triPoint ℓ (z v) + η v) ∈ X) →
      (∀ u, p + O (triPoint ℓ u) ∈ Sqi q (b ^ 2) (8 * b) → ∃ v, z v = u) →
      (∀ y ∈ X, y ∈ Sqi q (b ^ 2) (8 * b) → ∃ v, p + O (triPoint ℓ (z v) + η v) = y) →
      (X.card : ℝ) ≤ b ^ 5 →
      1 / 2 * (co η ⬝ᵥ S.TM G J z (dom q p O b) *ᵥ co η) - C * (b ^ 64)⁻¹ ≤ S.En G q (b ^ 2) b X := by
  classical
  obtain ⟨C₁, hC₁, h1⟩ := S.pairs_low hn hm hℓ J
  obtain ⟨C₂, hC₂, h2⟩ := hr.near_lat hℓ (fun ξ hξ => by
    have h4 := hG ξ
    rw [S.dual ξ hξ] at h4
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 (sq_nonneg _))) hG0
  refine ⟨4 * C₁ + 12 * C₂ ^ 2, max 2 (16 / ℓ), by positivity, (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _),
    fun b hb q p O κ _ _ z hz η hη X hP hPX hsite hout hcard => ?_⟩
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hb
  have hbℓ : 16 / ℓ ≤ b := (le_max_right _ _).trans hb
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  set ω := 2 * (b ^ 23)⁻¹ with hω
  have hω0 : 0 ≤ ω := by positivity
  have hbinv : (b ^ 23)⁻¹ ≤ b⁻¹ := inv_anti₀ hb0 (le_self_pow₀ hb1 (by norm_num))
  have hbinv2 : b⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hb2
  have hbinv3 : b⁻¹ ≤ ℓ / 16 := by
    have := inv_anti₀ (by positivity) hbℓ
    rwa [inv_div] at this
  have hω1 : ω ≤ 1 := by rw [hω]; linarith
  have hωℓ : 2 * ω ≤ ℓ / 4 := by rw [hω]; linarith
  set P : κ → Plane := fun v => p + O (triPoint ℓ (z v) + η v) with hPd
  set D := dom q p O b with hD
  have hDm : MeasurableSet D := measurableSet_dom q p O b
  have hcκ : (Fintype.card κ : ℝ) ≤ b ^ 5 := by
    refine le_trans ?_ hcard
    have : (Finset.univ.image P).card ≤ X.card := Finset.card_le_card fun y hy => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy; exact hPX v
    rw [Finset.card_image_of_injective _ hP, Finset.card_univ] at this
    exact_mod_cast this
  -- the pair terms
  have g1 := h1 ω hω0 hωℓ p O hz η hη X hP hPX
  -- the Fourier part
  set f : Plane → ℝ := fun x => (∑ y ∈ X, G.F (x - y)) ^ 2 with hf
  have hfc : Continuous f := (continuous_finsetSum _ fun y _ =>
    G.continuous_F.comp (continuous_id.sub continuous_const)).pow 2
  have hfi : ∀ r, IntegrableOn f (Sqi q (b ^ 2) r) := fun r =>
    hfc.continuousOn.integrableOn_compact (isCompact_Sqi _ _ _)
  have g2 : ∫ x in Sqi q (b ^ 2) (9 * b), f x ≤ ∫ x in Sqi q (b ^ 2) b, f x :=
    setIntegral_mono_set (hfi b) (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall (Sqi_mono (by linarith)))
  set φ : Plane → Plane := fun x => p + O x with hφ
  have hφmp : MeasurePreserving φ := (measurePreserving_add_left volume p).comp O.measurePreserving
  have hφe : MeasurableEmbedding φ := ((Homeomorph.addLeft p).measurableEmbedding).comp
    O.toHomeomorph.measurableEmbedding
  have g3 : ∫ x in D, f (φ x) = ∫ x in Sqi q (b ^ 2) (9 * b), f x :=
    hφmp.setIntegral_preimage_emb hφe f (Sqi q (b ^ 2) (9 * b))
  have hvol : volume D ≤ ENNReal.ofReal (b ^ 4) := by
    have : volume D = volume (Sqi q (b ^ 2) (9 * b)) :=
      hφmp.measure_preimage (isClosed_Sqi _ _ _).measurableSet.nullMeasurableSet
    rw [this]
    refine (measure_mono (Sqi_subset (by positivity))).trans (le_of_eq ?_)
    rw [volume_Sq _ (by positivity)]; congr 1; ring
  have hvolr : volume.real D ≤ b ^ 4 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  have hvoltop : volume D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  set a : Plane → ℝ := fun x => ∑ v, G.dF (x - triPoint ℓ (z v)) (η v) with ha
  set r := C₂ * (ω ^ 2 + ((1 + b) ^ 60)⁻¹ * (1 + b ^ 5)) with hrd
  have hpt : ∀ x ∈ D, a x ^ 2 - 2 * (C₂ * ω) * r ≤ f (φ x) := fun x hx => by
    set W := X \ Finset.univ.image P with hW
    have hx' : φ x ∈ Sqi q (b ^ 2) (9 * b) := hx
    have far : ∀ y, y ∉ Sqi q (b ^ 2) (8 * b) → b ≤ ‖φ x - y‖ := fun y hy => by
      by_contra hlt
      have := Sqi_near hx' (y := y) (t := b) (by rw [norm_sub_rev]; exact (not_le.mp hlt).le)
      exact hy (by rwa [show 9 * b - b = 8 * b by ring] at this)
    have h3 := h2 b ω hb0.le hω0 hω1 hz η hη x (φ x) W (fun y hy => far y fun hy' => by
        obtain ⟨hyX, hyn⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨v, hv⟩ := hout y hyX hy'
        exact hyn (hv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v))) fun u hu => by
      have h4 := far (φ (triPoint ℓ u)) fun hy' => by
        obtain ⟨v, hv⟩ := hsite u hy'
        exact hu v hv
      rw [hφ] at h4; dsimp only at h4
      rwa [add_sub_add_left_eq_sub, ← map_sub, O.norm_map] at h4
    obtain ⟨h4, h5⟩ := h3
    have e1 : ∑ y ∈ X, G.F (φ x - y) = ∑ v, G.F (x - (triPoint ℓ (z v) + η v)) + ∑ y ∈ W, G.F (φ x - y) := by
      have hsub : Finset.univ.image P ⊆ X := fun y hy => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy; exact hPX v
      rw [← Finset.sum_sdiff hsub, add_comm, Finset.sum_image fun a _ b _ hab => hP hab]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hφ, hPd]; dsimp only
      rw [add_sub_add_left_eq_sub, ← map_sub, G.F_isometry]
    have hWc : (W.card : ℝ) ≤ b ^ 5 := le_trans (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) hcard
    have h6 : |∑ y ∈ X, G.F (φ x - y) + a x| ≤ r := by
      rw [e1]
      refine h5.trans ?_
      rw [hrd]
      gcongr
    change a x ^ 2 - 2 * (C₂ * ω) * r ≤ (∑ y ∈ X, G.F (φ x - y)) ^ 2
    set s := ∑ y ∈ X, G.F (φ x - y)
    have h7 : |a x| * |s + a x| ≤ C₂ * ω * r := mul_le_mul h4 h6 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h7
    have h8 := le_abs_self (a x * (s + a x))
    nlinarith [sq_nonneg (s + a x)]
  have hac : Continuous a := continuous_finsetSum _ fun v _ =>
    (G.continuous_dF _).comp (continuous_id.sub continuous_const)
  have hai : Integrable fun x => a x ^ 2 := by
    have := integrable_gf_sum hr ℓ z (co η)
    simpa only [ha, sum_dF G ℓ z] using this
  have g4 : (∫ x in D, a x ^ 2) - 2 * (C₂ * ω) * r * b ^ 4 ≤ ∫ x in D, f (φ x) := by
    have hfφ : IntegrableOn (fun x => f (φ x)) D :=
      (hφmp.integrableOn_comp_preimage hφe).mpr (hfi (9 * b))
    have hci : IntegrableOn (fun _ : Plane => 2 * (C₂ * ω) * r) D := integrableOn_const hvoltop
    have h3 : ∫ x in D, (a x ^ 2 - 2 * (C₂ * ω) * r) ≤ ∫ x in D, f (φ x) :=
      setIntegral_mono_on (hai.integrableOn.sub hci) hfφ hDm hpt
    rw [integral_sub hai.integrableOn hci, setIntegral_const, smul_eq_mul] at h3
    have h4 : 0 ≤ 2 * (C₂ * ω) * r := by positivity
    have h5 := mul_le_mul_of_nonneg_right hvolr h4
    linarith
  -- the errors
  have hr1 : r ≤ 6 * C₂ * (b ^ 46)⁻¹ := by
    have k1 : ω ^ 2 = 4 * (b ^ 46)⁻¹ := by rw [hω, mul_pow, inv_pow, ← pow_mul]; norm_num
    have k2 : ((1 + b) ^ 60)⁻¹ * (1 + b ^ 5) ≤ 2 * (b ^ 46)⁻¹ := by
      have k3 : ((1 + b) ^ 60)⁻¹ ≤ (b ^ 60)⁻¹ := inv_anti₀ (by positivity) (by gcongr; linarith)
      have k4 : 1 + b ^ 5 ≤ 2 * b ^ 14 := by
        have := one_le_pow₀ hb1 (n := 14)
        have := pow_le_pow_right₀ hb1 (show 5 ≤ 14 by norm_num)
        linarith
      calc ((1 + b) ^ 60)⁻¹ * (1 + b ^ 5) ≤ (b ^ 60)⁻¹ * (2 * b ^ 14) := by gcongr
        _ = 2 * (b ^ 46)⁻¹ := by
          rw [show b ^ 60 = b ^ 46 * b ^ 14 by ring, mul_inv]
          have : (b ^ 14)⁻¹ * b ^ 14 = 1 := inv_mul_cancel₀ (by positivity)
          linear_combination 2 * (b ^ 46)⁻¹ * this
    rw [hrd, k1]
    calc C₂ * (4 * (b ^ 46)⁻¹ + ((1 + b) ^ 60)⁻¹ * (1 + b ^ 5)) ≤ C₂ * (4 * (b ^ 46)⁻¹ + 2 * (b ^ 46)⁻¹) := by gcongr
      _ = _ := by ring
  have g5 : 2 * (C₂ * ω) * r * b ^ 4 ≤ 24 * C₂ ^ 2 * (b ^ 64)⁻¹ := by
    calc 2 * (C₂ * ω) * r * b ^ 4 ≤ 2 * (C₂ * ω) * (6 * C₂ * (b ^ 46)⁻¹) * b ^ 4 := by gcongr
      _ = 24 * C₂ ^ 2 * (b ^ 65)⁻¹ := by
        rw [hω, show b ^ 65 = b ^ 23 * b ^ 42 by ring, show b ^ 46 = b ^ 42 * b ^ 4 by ring, mul_inv, mul_inv]
        have : (b ^ 4)⁻¹ * b ^ 4 = 1 := inv_mul_cancel₀ (by positivity)
        linear_combination 24 * C₂ ^ 2 * (b ^ 23)⁻¹ * (b ^ 42)⁻¹ * this
      _ ≤ _ := by
        have := inv_anti₀ (by positivity : 0 < b ^ 64) (pow_le_pow_right₀ hb1 (show 64 ≤ 65 by norm_num))
        gcongr
  have g6 : C₁ * ω ^ 3 * Fintype.card κ ≤ 8 * C₁ * (b ^ 64)⁻¹ := by
    calc C₁ * ω ^ 3 * Fintype.card κ ≤ C₁ * ω ^ 3 * b ^ 5 := by gcongr
      _ = _ := by
        rw [hω, show b ^ 64 = b ^ 23 * b ^ 23 * b ^ 18 by ring, mul_inv, mul_inv]
        have h23 : (b ^ 23)⁻¹ = (b ^ 5)⁻¹ * (b ^ 18)⁻¹ := by rw [← mul_inv]; congr 1; ring
        have : (b ^ 5)⁻¹ * b ^ 5 = 1 := inv_mul_cancel₀ (by positivity)
        calc C₁ * (2 * (b ^ 23)⁻¹) ^ 3 * b ^ 5 = 8 * C₁ * ((b ^ 23)⁻¹ * (b ^ 23)⁻¹ * ((b ^ 23)⁻¹ * b ^ 5)) := by ring
          _ = 8 * C₁ * ((b ^ 23)⁻¹ * (b ^ 23)⁻¹ * ((b ^ 18)⁻¹ * ((b ^ 5)⁻¹ * b ^ 5))) := by
            linear_combination 8 * C₁ * (b ^ 23)⁻¹ * (b ^ 23)⁻¹ * b ^ 5 * h23
          _ = _ := by rw [this, mul_one]
  have g7 := S.TM_quad hr J z D η
  unfold En
  rw [g7]
  have hdef : ∫ x in Sqi q (b ^ 2) b, (∑ y ∈ X, G.F (x - y)) ^ 2 = ∫ x in Sqi q (b ^ 2) b, f x := rfl
  have hdef2 : ∫ x in D, (∑ v, G.dF (x - triPoint ℓ (z v)) (η v)) ^ 2 = ∫ x in D, a x ^ 2 := rfl
  rw [hdef, hdef2]
  linarith

end SPair

end LJ.Low
