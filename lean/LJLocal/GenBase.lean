import LJLocal.StatementGen
import LJLocal.GenLocal

/-!
# Reduction of general exponents to spacing `aLJ`
-/

open Filter Topology MeasureTheory

namespace LJ.Gen

open LJ
open OAI.SharpPlanar (b b_pos b_sq hexNat)

lemma Z_eq (s : ℝ) : Z s = Zs (s / 2) := by
  unfold Z Zs
  refine tsum_congr fun p => ?_
  have h := norm_triPoint_sq 1 p.1
  rw [one_pow, one_mul] at h
  rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

section

variable {m n : ℝ} (hn : 2 < n) (hm : n < m)

include hn hm

lemma Zm_pos : 0 < Z m := by rw [Z_eq]; exact Zs_pos (by linarith)
omit hm in
lemma Zn_pos : 0 < Z n := by rw [Z_eq]; exact Zs_pos (by linarith)

lemma spacing_pos : 0 < spacing m n :=
  Real.rpow_pos_of_pos (div_pos (Zm_pos hn hm) (Zn_pos hn)) _

lemma spacing_rpow : spacing m n ^ (m - n) = Z m / Z n := by
  have h1 := div_pos (Zm_pos hn hm) (Zn_pos hn)
  rw [spacing, ← Real.rpow_mul h1.le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]

/-- The normalised potential. -/
noncomputable def pair : PowPair where
  p := m / 2
  q := n / 2
  A := n * spacing m n ^ (-m) / (m - n)
  B := m * spacing m n ^ (-n) / (m - n)
  hq := by linarith
  hpq := by linarith
  hA := div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (spacing_pos hn hm) _)) (by linarith)
  hB := div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (spacing_pos hn hm) _)) (by linarith)
  stat := by
    have h1 := spacing_rpow hn hm
    have h2 : spacing m n ^ (-n) = spacing m n ^ (-m) * (Z m / Z n) := by
      rw [← h1, ← Real.rpow_add (spacing_pos hn hm)]; congr 1; ring
    have h3 : m - n ≠ 0 := by linarith
    have h4 := (Zn_pos hn).ne'
    rw [h2, ← Z_eq, ← Z_eq]
    field_simp

lemma V_eq {r : ℝ} (hr : 0 < r) : V m n r = (pair hn hm).v (r ^ 2 / spacing m n ^ 2) := by
  have ha := spacing_pos hn hm
  have h : ∀ k : ℝ, spacing m n ^ (-k) * (r ^ 2 / spacing m n ^ 2) ^ (-(k / 2)) = r ^ (-k) := by
    intro k
    rw [← div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * -(k / 2) = -k by push_cast; ring, Real.div_rpow hr.le ha.le]
    have := (Real.rpow_pos_of_pos ha (-k)).ne'
    field_simp
  unfold V PowPair.v pair
  dsimp only
  rw [← h m, ← h n]
  ring

lemma norm_triPoint_div (p : ℤ × ℤ) :
    ‖triPoint (spacing m n) p‖ ^ 2 / spacing m n ^ 2 = hexNat p := by
  have ha := spacing_pos hn hm
  rw [norm_triPoint_sq]; field_simp

lemma V_site (p : NZ) : V m n ‖triPoint (spacing m n) p.1‖ = (pair hn hm).v (hexNat p.1) := by
  have h1 : 0 < ‖triPoint (spacing m n) p.1‖ := by
    have h2 := norm_triPoint_sq (spacing m n) p.1
    have h3 : 0 < ‖triPoint (spacing m n) p.1‖ ^ 2 := by
      rw [h2]; exact mul_pos (pow_pos (spacing_pos hn hm) 2) (hexNat_pos p)
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h] at h3; norm_num at h3
  rw [V_eq hn hm h1, norm_triPoint_div hn hm]

lemma e_eq : e m n = (1 / 2) * ∑' p : NZ, (pair hn hm).v (hexNat p.1) := by
  unfold e
  congr 1
  exact tsum_congr fun p => V_site hn hm p

omit hn hm in
lemma sum_erase_eq_two {N : ℕ} (F : Fin N → Fin N → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, F i j = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, F i j := by
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, F i j =
      ∑ j ∈ Finset.Ioi i, F i j + ∑ j ∈ Finset.Iio i, F i j := by
    intro i
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      rw [ne_comm, ne_iff_lt_or_gt]
    · rw [Finset.disjoint_left]
      intro j hj hj'
      rw [Finset.mem_Ioi] at hj
      rw [Finset.mem_Iio] at hj'
      exact lt_irrefl _ (hj.trans hj')
  have h2 : ∑ i, ∑ j ∈ Finset.Iio i, F i j = ∑ j, ∑ i ∈ Finset.Ioi j, F i j :=
    Finset.sum_comm' (fun i j => by simp)
  have h3 : ∑ j, ∑ i ∈ Finset.Ioi j, F i j = ∑ j, ∑ i ∈ Finset.Ioi j, F j i :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hF i j
  simp only [h1, Finset.sum_add_distrib]
  rw [h2, h3]; ring

lemma excess_eq {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x) :
    excess m n x = (pair hn hm).exc (sq (spacing m n) x) := by
  have h1 : ∑ i, ∑ j ∈ Finset.univ.erase i, (pair hn hm).v (sq (spacing m n) x i j) =
      2 * energy m n x := by
    unfold energy
    rw [← sum_erase_eq_two (fun i j => V m n (dist (x i) (x j))) (fun i j => by rw [dist_comm])]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have h2 : 0 < dist (x i) (x j) := dist_pos.mpr fun h => Finset.ne_of_mem_erase hj (hx h).symm
    rw [V_eq hn hm h2, dist_eq_norm]; rfl
  unfold excess PowPair.exc
  rw [h1, e_eq hn hm]; ring

end

/-! ### Scaling -/

/-- The configuration rescaled to spacing `aLJ`. -/
noncomputable def resc (a : ℝ) {ι : Type*} (x : ι → Plane) : ι → Plane := fun i => (aLJ / a) • x i

section

variable {a : ℝ} (ha : 0 < a)

include ha

lemma resc_injective {ι : Type*} {x : ι → Plane} (hx : Function.Injective x) :
    Function.Injective (resc a x) := fun i j h =>
  hx (smul_right_injective Plane (div_pos aLJ_pos ha).ne' h)

lemma sq_resc {N : ℕ} (x : Fin N → Plane) : sq aLJ (resc a x) = sq a x := by
  funext i j
  have h := aLJ_pos
  unfold sq resc
  rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

lemma triPoint_resc (p : ℤ × ℤ) : triPoint aLJ p = (aLJ / a) • triPoint a p := by
  have h : aLJ / a * a = aLJ := div_mul_cancel₀ _ ha.ne'
  ext i
  fin_cases i
  · change aLJ * ((p.1 : ℝ) + (p.2 : ℝ) / 2) = aLJ / a * (a * ((p.1 : ℝ) + (p.2 : ℝ) / 2))
    rw [← mul_assoc, h]
  · change aLJ * (Real.sqrt 3 / 2 * (p.2 : ℝ)) = aLJ / a * (a * (Real.sqrt 3 / 2 * (p.2 : ℝ)))
    linear_combination (-(Real.sqrt 3 / 2 * (p.2 : ℝ))) * h

lemma regular_iff (R ε : ℝ) {ι : Type*} (x : ι → Plane) (i : ι) :
    Regular a R ε x i ↔ Local.Good (aLJ / a * R) (aLJ / a * ε) (resc a x) i := by
  have h0 := aLJ_pos
  set c := aLJ / a with hc
  have hc0 : 0 < c := div_pos h0 ha
  have hca : aLJ = c * a := by rw [hc, div_mul_cancel₀ _ ha.ne']
  have h1 : ∀ p, ‖triPoint aLJ p‖ ≤ c * R + aLJ ↔ ‖triPoint a p‖ ≤ R + a := fun p => by
    rw [triPoint_resc ha, ← hc, norm_smul, Real.norm_of_nonneg hc0.le, hca, ← mul_add,
      mul_le_mul_iff_right₀ hc0]
  have h2 : min (c * ε) (aLJ / 4) = c * min ε (a / 4) := by
    rw [mul_min_of_nonneg _ _ hc0.le, hca]; congr 1; ring
  have h3 : ∀ (Q : Plane ≃ₗᵢ[ℝ] Plane) (p : ℤ × ℤ) (j : ι),
      ‖resc a x j - resc a x i - Q (triPoint aLJ p)‖ ≤ min (c * ε) (aLJ / 4) ↔
        ‖x j - x i - Q (triPoint a p)‖ ≤ min ε (a / 4) := fun Q p j => by
    have : resc a x j - resc a x i - Q (triPoint aLJ p) = c • (x j - x i - Q (triPoint a p)) := by
      rw [triPoint_resc ha, ← hc, map_smul, smul_sub, smul_sub]; rfl
    rw [this, norm_smul, Real.norm_of_nonneg hc0.le, h2, mul_le_mul_iff_right₀ hc0]
  have h4 : ∀ j, ‖resc a x j - resc a x i‖ ≤ c * R ↔ ‖x j - x i‖ ≤ R := fun j => by
    have : resc a x j - resc a x i = c • (x j - x i) := by rw [smul_sub]; rfl
    rw [this, norm_smul, Real.norm_of_nonneg hc0.le, mul_le_mul_iff_right₀ hc0]
  unfold Regular Local.Good
  refine exists_congr fun Q => exists_congr fun σ => and_congr ?_ ?_
  · exact forall_congr' fun p => by rw [h1, h3]
  · exact forall_congr' fun j => by
      rw [h4]
      exact imp_congr_right fun _ => exists_congr fun p => by rw [h1]

end

/-! ### The local theorem -/

lemma const_le {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεa : ε ≤ aLJ / 4) :
    (1 + (1 + 2.1 * (Local.nuR R : ℝ)) ^ 2) * (Local.tauR R ε ^ 2)⁻¹ ≤
      3000000 / aLJ ^ 4 * max R aLJ ^ 6 * (ε ^ 2)⁻¹ := by
  have ha := aLJ_pos
  set ρ := max R aLJ with hρ
  have h1 : R ≤ ρ := le_max_left _ _
  have h2 : aLJ ≤ ρ := le_max_right _ _
  have hρ0 : 0 < ρ := ha.trans_le h2
  set t := ρ / aLJ with ht
  have ht1 : 1 ≤ t := (one_le_div ha).mpr h2
  have hs : (1.7 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hν : (Local.nuR R : ℝ) ≤ 4 * t := by
    have h3 : 2 * (R + aLJ) / (Real.sqrt 3 * aLJ) ≤ 40 / 17 * t := by
      rw [ht, ← mul_div_assoc, div_le_div_iff₀ (by positivity) ha]
      have h4 : 2 * (R + aLJ) ≤ 4 * ρ := by linarith
      have h5 := mul_le_mul_of_nonneg_right h4 ha.le
      have h6 : 4 * ρ * aLJ ≤ 40 / 17 * ρ * (Real.sqrt 3 * aLJ) := by
        have := mul_le_mul_of_nonneg_right hs (show 0 ≤ ρ * aLJ by positivity)
        linarith
      linarith
    have h4 : (Local.nuR R : ℝ) < 2 * (R + aLJ) / (Real.sqrt 3 * aLJ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hν0 : (0 : ℝ) < Local.nuR R := by exact_mod_cast Local.nuR_pos hR
  have h5 : 1 + (1 + 2.1 * (Local.nuR R : ℝ)) ^ 2 ≤ 90 * t ^ 2 := by
    have h6 : 1 + 2.1 * (Local.nuR R : ℝ) ≤ 9.4 * t := by linarith
    have h7 := pow_le_pow_left₀ (by positivity) h6 2
    nlinarith
  set w := aLJ / ε with hw
  have hw4 : 4 ≤ w := by rw [hw, le_div_iff₀ hε]; linarith
  have hw0 : 0 < w := by linarith
  have h6 : (Local.tauR R ε ^ 2)⁻¹ ≤ 32000 * w ^ 2 * t ^ 4 := by
    have ht4 : 1 ≤ t ^ 4 := one_le_pow₀ ht1
    unfold Local.tauR
    rcases min_cases (1 / 50 : ℝ) (ε / (11 * aLJ * (Local.nuR R : ℝ) ^ 2)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      have h7 : 16 ≤ w ^ 2 := by nlinarith
      have h8 : 16 * 1 ≤ w ^ 2 * t ^ 4 := mul_le_mul h7 ht4 zero_le_one (by positivity)
      norm_num
      linarith
    · rw [h]
      have h7 : ((ε / (11 * aLJ * (Local.nuR R : ℝ) ^ 2)) ^ 2)⁻¹ =
          121 * w ^ 2 * (Local.nuR R : ℝ) ^ 4 := by
        rw [hw]; field_simp; norm_num
      rw [h7]
      have h8 := pow_le_pow_left₀ hν0.le hν 4
      have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 121 * w ^ 2 by positivity)
      refine h9.trans ?_
      have : 0 ≤ w ^ 2 * t ^ 4 := by positivity
      nlinarith
  calc (1 + (1 + 2.1 * (Local.nuR R : ℝ)) ^ 2) * (Local.tauR R ε ^ 2)⁻¹
      ≤ 90 * t ^ 2 * (32000 * w ^ 2 * t ^ 4) :=
        mul_le_mul h5 h6 (by positivity) (by positivity)
    _ ≤ 3000000 * (w ^ 2 * t ^ 6) := by
        have : 0 ≤ w ^ 2 * t ^ 6 := by positivity
        nlinarith
    _ = _ := by rw [hw, ht]; field_simp

/-- The local theorem at spacing `aLJ`. -/
theorem nBad_le (L : PowPair) : ∃ K : ℝ, 0 < K ∧ ∀ R ε : ℝ, 0 < R → 0 < ε → ε ≤ aLJ / 4 →
    ∀ (N : ℕ) (x : Fin N → Plane), Function.Injective x →
      (Local.nBad R ε x : ℝ) ≤ K * max R aLJ ^ 6 * (ε ^ 2)⁻¹ * L.exc (sq aLJ x) := by
  classical
  have ha := aLJ_pos
  obtain ⟨K, hK, h⟩ := Local.card_nonhex_gen L
  refine ⟨K * (3000000 / aLJ ^ 4), by positivity, fun R ε hR hε hεa N x hx => ?_⟩
  have hτ := Local.tauR_pos hR hε
  have h1 := h (Local.tauR R ε) hτ (min_le_left _ _) N x hx
  have h2 := Local.nBad_le_nonhex hx hR hε hεa
  have h3 := const_le hR hε hεa
  have h4 : 0 ≤ L.exc (sq aLJ x) := by
    have h5 : 0 ≤ K * (Local.tauR R ε ^ 2)⁻¹ * L.exc (sq aLJ x) := (Nat.cast_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_right h5 (by positivity)
  calc (Local.nBad R ε x : ℝ) ≤ _ := h2
    _ ≤ (1 + (1 + 2.1 * (Local.nuR R : ℝ)) ^ 2) *
        (K * (Local.tauR R ε ^ 2)⁻¹ * L.exc (sq aLJ x)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * ((1 + (1 + 2.1 * (Local.nuR R : ℝ)) ^ 2) * (Local.tauR R ε ^ 2)⁻¹) *
        L.exc (sq aLJ x) := by ring
    _ ≤ K * (3000000 / aLJ ^ 4 * max R aLJ ^ 6 * (ε ^ 2)⁻¹) * L.exc (sq aLJ x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK.le) h4
    _ = _ := by ring

/-- The excess is at least of the order `√N`. -/
theorem exc_ge_sqrt (L : PowPair) : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (x : Fin N → Plane),
    Function.Injective x → c * Real.sqrt N ≤ L.exc (sq aLJ x) := by
  classical
  obtain ⟨K, hK, h⟩ := Local.card_nonhex_gen L
  refine ⟨1 / (10000 * K), by positivity, fun N x hx => ?_⟩
  have h1 := h (1 / 50) (by norm_num) le_rfl N x hx
  set k : ℝ := ((Finset.univ.filter fun i => ¬ Local.Hexagonal (1 / 50) x i).card : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have h2 : Real.sqrt N ≤ 4 * k := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero, Real.sqrt_zero]; positivity
    · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have := Local.card_le_ten_sq h0 x
      nlinarith
  norm_num at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  linarith

lemma exc_nonneg (L : PowPair) {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x) :
    0 ≤ L.exc (sq aLJ x) := by
  obtain ⟨c, hc, h⟩ := exc_ge_sqrt L
  exact (by positivity : (0 : ℝ) ≤ c * Real.sqrt N).trans (h N x hx)

section

variable {m n : ℝ} (hn : 2 < n) (hm : n < m)

include hn hm

lemma excess_resc {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x) :
    excess m n x = (pair hn hm).exc (sq aLJ (resc (spacing m n) x)) := by
  rw [excess_eq hn hm hx, sq_resc (spacing_pos hn hm)]

lemma nDefective_eq (R ε : ℝ) {N : ℕ} (x : Fin N → Plane) :
    nDefective (spacing m n) R ε x = Local.nBad (aLJ / spacing m n * R) (aLJ / spacing m n * ε)
      (resc (spacing m n) x) := by
  unfold nDefective Local.nBad
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
    not_congr (regular_iff (spacing_pos hn hm) R ε x i))

lemma excess_pos {N : ℕ} (hN : 1 ≤ N) {x : Fin N → Plane} (hx : Function.Injective x) :
    0 < excess m n x := by
  obtain ⟨c, hc, h⟩ := exc_ge_sqrt (pair hn hm)
  rw [excess_resc hn hm hx]
  have h1 := h N _ (resc_injective (spacing_pos hn hm) hx)
  have h2 : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  exact lt_of_lt_of_le (by positivity) h1

end

/-- Theorem 1.4 for all exponents. -/
theorem localOrder : LocalOrder := by
  intro m n hn hm
  have ha := spacing_pos hn hm
  have h0 := aLJ_pos
  obtain ⟨K, hK, h⟩ := nBad_le (pair hn hm)
  set a := spacing m n with hadef
  set c := aLJ / a with hc
  have hc0 : 0 < c := div_pos h0 ha
  have hca : c * a = aLJ := div_mul_cancel₀ _ ha.ne'
  refine ⟨K * c ^ 4, by positivity, fun R ε hR hε hεa N x hx => ?_⟩
  have h1 := h (c * R) (c * ε) (by positivity) (by positivity)
    (by rw [← hca, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hεa hc0.le) N _
    (resc_injective ha hx)
  rw [nDefective_eq hn hm, excess_resc hn hm hx, ← hadef]
  refine h1.trans (le_of_eq ?_)
  have h2 : max (c * R) aLJ = c * max R a := by rw [mul_max_of_nonneg _ _ hc0.le, hca]
  rw [h2]
  field_simp

end LJ.Gen
