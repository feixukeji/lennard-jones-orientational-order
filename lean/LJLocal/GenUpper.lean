import LJLocal.GenBase
import LJLocal.HardLat
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Box

/-!
# Lattice pieces: the upper bound for the surface energy, for all exponents
-/

open Filter Topology MeasureTheory

namespace LJ.Gen

open LJ
open OAI.SharpPlanar (hexNat)

/-! ### One-dimensional sums -/

lemma sum_Ioc_rpow_le {s : ℝ} (hs : 1 < s) {j : ℕ} (hj : 1 ≤ j) (M : ℕ) :
    ∑ k ∈ Finset.Ioc j M, (k : ℝ) ^ (-s) ≤ (j : ℝ) ^ (1 - s) / (s - 1) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  rcases le_total M j with h | h
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg hj0.le _) (by linarith)
  have h1 : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (j : ℝ) M) := fun x hx y _ hxy =>
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hj0 hx.1) hxy (by linarith)
  have h2 := AntitoneOn.sum_le_integral_Ico h h1
  have h3 : ∑ k ∈ Finset.Ioc j M, (k : ℝ) ^ (-s) =
      ∑ i ∈ Finset.Ico j M, (((i + 1 : ℕ) : ℝ)) ^ (-s) := by
    rw [Finset.sum_Ico_add' (fun k : ℕ => (k : ℝ) ^ (-s)) j M 1]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp
  rw [h3]
  refine h2.trans ?_
  rw [integral_rpow (Or.inr ⟨by linarith, fun h0 => by
    rw [Set.uIcc_of_le (by exact_mod_cast h)] at h0; exact absurd h0.1 (not_le.mpr hj0)⟩)]
  have h4 : (0 : ℝ) ≤ (M : ℝ) ^ (-s + 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have e : (-s + 1) = -(s - 1) := by ring
  have e2 : (1 - s) = -(s - 1) := by ring
  rw [e] at h4 ⊢
  rw [e2, div_neg, ← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- `∑ min(k, r) k^{1-ν}` is bounded by a sum up to `r`. -/
lemma sum_min_le {ν : ℝ} (hν : 2 < ν) (r M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (min k r : ℕ) * (k : ℝ) ^ (1 - ν) ≤
      (1 + 1 / (ν - 2)) * ∑ j ∈ Finset.Icc 1 r, (j : ℝ) ^ (2 - ν) := by
  have h1 : ∀ k ∈ Finset.Icc 1 M, ((min k r : ℕ) : ℝ) * (k : ℝ) ^ (1 - ν) =
      ∑ j ∈ Finset.Icc 1 r, if j ≤ k then (k : ℝ) ^ (1 - ν) else 0 := by
    intro k _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have : (Finset.Icc 1 r).filter (fun j => j ≤ k) = Finset.Icc 1 (min k r) := by
      ext j; simp; omega
    rw [this, Nat.card_Icc, Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj' : (0 : ℝ) < j := by linarith
  have h2 := sum_Ioc_rpow_le (s := ν - 1) (by linarith) hj1 M
  rw [← Finset.sum_filter]
  have h3 : (Finset.Icc 1 M).filter (fun k => j ≤ k) ⊆ insert j (Finset.Ioc j M) := by
    intro k; simp; omega
  have h4 : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => j ≤ k), (k : ℝ) ^ (1 - ν) ≤
      (j : ℝ) ^ (1 - ν) + ∑ k ∈ Finset.Ioc j M, (k : ℝ) ^ (1 - ν) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun k _ _ =>
      Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (le_of_eq ?_)
    rw [Finset.sum_insert (by simp)]
  have e : -(ν - 1) = 1 - ν := by ring
  have e2 : 1 - (ν - 1) = 2 - ν := by ring
  have e3 : ν - 1 - 1 = ν - 2 := by ring
  rw [e, e2, e3] at h2
  have h5 : (j : ℝ) ^ (1 - ν) ≤ (j : ℝ) ^ (2 - ν) :=
    Real.rpow_le_rpow_of_exponent_le hj0 (by linarith)
  calc _ ≤ _ := h4
    _ ≤ (j : ℝ) ^ (2 - ν) + (j : ℝ) ^ (2 - ν) / (ν - 2) := add_le_add h5 h2
    _ = _ := by ring

/-- The sum up to `r ~ √N` is `O(Σ_ν(N) / √N)`. -/
lemma sum_surf_le {ν : ℝ} (hν : 2 < ν) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    Real.sqrt N * ∑ j ∈ Finset.Icc 1 (Nat.sqrt N + 1), (j : ℝ) ^ (2 - ν) ≤ C * surf ν N := by
  have hr : ∀ N : ℕ, 2 ≤ N → ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt N := by
    intro N hN
    have h1 : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
    have h2 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
    push_cast; linarith
  rcases lt_trichotomy ν 3 with h | h | h
  · -- `ν < 3`
    refine ⟨2 ^ (3 - ν) * (1 + 1 / (3 - ν)), by
      have : 0 < 3 - ν := by linarith
      positivity, fun N hN => ?_⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h3 : 0 < 3 - ν := by linarith
    set r := Nat.sqrt N + 1 with hrdef
    have hr1 : 1 ≤ r := by omega
    have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have h1 : AntitoneOn (fun x : ℝ => x ^ (2 - ν)) (Set.Icc ((1 : ℕ) : ℝ) r) := fun x hx y _ hxy =>
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx.1) hxy (by linarith)
    have h2 := AntitoneOn.sum_le_integral_Ico hr1 h1
    have h4 : ∑ j ∈ Finset.Icc 1 r, (j : ℝ) ^ (2 - ν) =
        1 + ∑ i ∈ Finset.Ico 1 r, (((i + 1 : ℕ) : ℝ)) ^ (2 - ν) := by
      rw [Finset.sum_Ico_add' (fun k : ℕ => (k : ℝ) ^ (2 - ν)) 1 r 1]
      have : Finset.Icc 1 r = insert 1 (Finset.Ico (1 + 1) (r + 1)) := by
        ext k; simp; omega
      rw [this, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    rw [integral_rpow (Or.inl (by linarith))] at h2
    have e : 2 - ν + 1 = 3 - ν := by ring
    rw [e, Nat.cast_one, Real.one_rpow] at h2
    have h5 : 1 ≤ (r : ℝ) ^ (3 - ν) := Real.one_le_rpow hr0 h3.le
    have h6 : ∑ j ∈ Finset.Icc 1 r, (j : ℝ) ^ (2 - ν) ≤ (1 + 1 / (3 - ν)) * (r : ℝ) ^ (3 - ν) := by
      rw [h4]
      have h7 : ((r : ℝ) ^ (3 - ν) - 1) / (3 - ν) ≤ (r : ℝ) ^ (3 - ν) / (3 - ν) :=
        div_le_div_of_nonneg_right (by linarith) h3.le
      calc _ ≤ (r : ℝ) ^ (3 - ν) + (r : ℝ) ^ (3 - ν) / (3 - ν) := add_le_add h5 (h2.trans h7)
        _ = _ := by ring
    have h7 : (r : ℝ) ^ (3 - ν) ≤ 2 ^ (3 - ν) * Real.sqrt N ^ (3 - ν) := by
      rw [← Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (hr N hN) h3.le
    have h8 : Real.sqrt N * Real.sqrt N ^ (3 - ν) = surf ν N := by
      unfold surf
      rw [if_pos h, Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      congr 1; ring
    rw [← h8]
    calc _ ≤ Real.sqrt N * ((1 + 1 / (3 - ν)) * (2 ^ (3 - ν) * Real.sqrt N ^ (3 - ν))) := by
          refine mul_le_mul_of_nonneg_left (h6.trans ?_) (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by ring
  · -- `ν = 3`
    subst h
    refine ⟨5, by norm_num, fun N hN => ?_⟩
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    unfold surf
    rw [if_neg (lt_irrefl _), if_pos rfl]
    set r := Nat.sqrt N + 1 with hrdef
    have h1 : ∑ j ∈ Finset.Icc 1 r, (j : ℝ) ^ (2 - 3 : ℝ) = ((harmonic r : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (2 - 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have h2 := harmonic_le_one_add_log r
    have hl2 : 1 / 2 ≤ Real.log N :=
      (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) hN2)
    have h3 : Real.log r ≤ Real.log 2 + 1 / 2 * Real.log N := by
      have h4 := Real.log_le_log (by positivity) (hr N hN)
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by linarith)).ne',
        Real.log_sqrt (by linarith)] at h4
      linarith
    have h5 := Real.log_two_lt_d9
    rw [h1]
    have h6 : ((harmonic r : ℚ) : ℝ) ≤ 5 * Real.log N := by linarith
    calc _ ≤ Real.sqrt N * (5 * Real.log N) :=
          mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)
      _ = _ := by ring
  · -- `ν > 3`
    have h1 : Summable fun j : ℕ => (j : ℝ) ^ (2 - ν) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine ⟨∑' j : ℕ, (j : ℝ) ^ (2 - ν), h1.tsum_pos
      (fun j => Real.rpow_nonneg (Nat.cast_nonneg _) _) 1 (by simp), fun N hN => ?_⟩
    unfold surf
    rw [if_neg (by linarith), if_neg h.ne', mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact h1.sum_le_tsum _ fun j _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

/-! ### Sums over the plane lattice -/

/-- The sup norm. -/
def supN (d : ℤ × ℤ) : ℕ := max d.1.natAbs d.2.natAbs

lemma mem_box_iff (d : ℤ × ℤ) (k : ℕ) : d ∈ Finset.box k ↔ supN d = k := by
  rw [Int.mem_box]; rfl

/-- Summation by boxes. -/
lemma tsum_box_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {g : ℤ × ℤ → ℝ} (hg : ∀ d, 0 ≤ g d)
    (h0 : g 0 = 0) (h1 : ∀ d, d ≠ 0 → g d ≤ f (supN d)) {C : ℝ}
    (hC : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, 8 * k * f k ≤ C) : Summable g ∧ ∑' d, g d ≤ C := by
  classical
  have key : ∀ T : Finset (ℤ × ℤ), ∑ d ∈ T, g d ≤ C := by
    intro T
    set M := T.sup supN with hM
    refine le_trans ?_ (hC M)
    have hsub : T ⊆ insert 0 ((Finset.Icc 1 M).biUnion fun k => Finset.box k) := by
      intro d hd
      by_cases hd0 : d = 0
      · rw [hd0]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨supN d, ?_, (mem_box_iff _ _).mpr rfl⟩)
        rw [Finset.mem_Icc]
        refine ⟨?_, Finset.le_sup hd⟩
        by_contra h
        apply hd0
        unfold supN at h
        exact Prod.ext (by simp; omega) (by simp; omega)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => hg d).trans ?_
    rw [Finset.sum_insert (by
      rw [Finset.mem_biUnion]
      rintro ⟨k, hk, h⟩
      rw [mem_box_iff] at h
      have := (Finset.mem_Icc.mp hk).1
      simp [supN] at h; omega), h0, zero_add]
    rw [Finset.sum_biUnion fun k _ l _ hkl => Finset.disjoint_left.mpr fun d hd hd' => hkl
      (((mem_box_iff _ _).mp hd).symm.trans ((mem_box_iff _ _).mp hd'))]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    refine (Finset.sum_le_card_nsmul _ _ (f k) fun d hd => ?_).trans (le_of_eq ?_)
    · rw [mem_box_iff] at hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        simp [supN] at hd; omega
      rw [← hd]; exact h1 d hd0
    · rw [Int.card_box (by omega), nsmul_eq_mul]; push_cast; ring
  have hs : Summable g := summable_of_sum_le hg key
  exact ⟨hs, hs.tsum_le_of_sum_le key⟩

/-! ### Exits -/

/-- Number of points of `S` that leave `S` under translation by `-d`. -/
def exits (S : Finset (ℤ × ℤ)) (d : ℤ × ℤ) : ℕ := (S.filter fun p => p - d ∉ S).card

lemma exits_le_card (S : Finset (ℤ × ℤ)) (d : ℤ × ℤ) : exits S d ≤ S.card :=
  Finset.card_filter_le _ _

lemma exits_zero (S : Finset (ℤ × ℤ)) : exits S 0 = 0 := by
  unfold exits
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp; rw [sub_zero]; exact not_not.mpr hp

lemma exits_add (S : Finset (ℤ × ℤ)) (d d' : ℤ × ℤ) :
    exits S (d + d') ≤ exits S d + exits S d' := by
  classical
  unfold exits
  have h1 : (S.filter fun p => p - (d + d') ∉ S) ⊆ (S.filter fun p => p - d ∉ S) ∪
      ((S.filter fun p => p - d' ∉ S).image fun p => p + d) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    by_cases h : p - d ∈ S
    · refine Or.inr ⟨p - d, Finset.mem_filter.mpr ⟨h, ?_⟩, by abel⟩
      rw [sub_sub]; exact hp.2
    · exact Or.inl ⟨hp.1, h⟩
  exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
    (add_le_add le_rfl Finset.card_image_le))

lemma exits_neg (S : Finset (ℤ × ℤ)) (d : ℤ × ℤ) : exits S (-d) = exits S d := by
  classical
  have h : ∀ c : ℤ × ℤ, exits S c + (S.filter fun p => p - c ∈ S).card = S.card := fun c => by
    unfold exits
    rw [add_comm]; exact Finset.card_filter_add_card_filter_not _
  have h1 : (S.filter fun p => p - (-d) ∈ S).card = (S.filter fun p => p - d ∈ S).card := by
    refine Finset.card_bij (fun p _ => p + d) (fun p hp => ?_) (fun p _ q _ e => add_right_cancel e)
      (fun q hq => ?_)
    · rw [Finset.mem_filter] at hp ⊢
      rw [sub_neg_eq_add] at hp
      exact ⟨hp.2, by rw [add_sub_cancel_right]; exact hp.1⟩
    · rw [Finset.mem_filter] at hq
      refine ⟨q - d, Finset.mem_filter.mpr ⟨hq.2, ?_⟩, by abel⟩
      rw [sub_neg_eq_add, sub_add_cancel]; exact hq.1
  have := h d
  have := h (-d)
  omega

lemma exits_nsmul (S : Finset (ℤ × ℤ)) (d : ℤ × ℤ) (k : ℕ) : exits S (k • d) ≤ k * exits S d := by
  induction k with
  | zero => rw [zero_smul, exits_zero, zero_mul]
  | succ k ih =>
    rw [succ_nsmul, Nat.succ_mul]
    exact (exits_add S _ _).trans (add_le_add ih le_rfl)

lemma exits_zsmul (S : Finset (ℤ × ℤ)) (d : ℤ × ℤ) (k : ℤ) :
    exits S (k • d) ≤ k.natAbs * exits S d := by
  rcases Int.natAbs_eq k with h | h
  · conv_lhs => rw [h]
    rw [natCast_zsmul]; exact exits_nsmul S d _
  · conv_lhs => rw [h]
    rw [neg_smul, exits_neg, natCast_zsmul]; exact exits_nsmul S d _

lemma exits_le (S : Finset (ℤ × ℤ)) {E : ℕ} (h1 : exits S (1, 0) ≤ E) (h2 : exits S (0, 1) ≤ E)
    (d : ℤ × ℤ) : exits S d ≤ 2 * supN d * E := by
  have e : d = d.1 • (1, 0) + d.2 • (0, 1) := by ext <;> simp
  have h3 : exits S d ≤ exits S (d.1 • (1, 0)) + exits S (d.2 • (0, 1)) := by
    conv_lhs => rw [e]
    exact exits_add S _ _
  have h4 := (exits_zsmul S (1, 0) d.1).trans (Nat.mul_le_mul (le_max_left _ d.2.natAbs) h1)
  have h5 := (exits_zsmul S (0, 1) d.2).trans (Nat.mul_le_mul (le_max_right d.1.natAbs _) h2)
  unfold supN
  calc _ ≤ _ := h3
    _ ≤ _ := add_le_add h4 h5
    _ = _ := by ring

/-! ### A compact set with `N` points -/

/-- Rows of length `⌊√N⌋`. -/
def rowS (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range N).image fun k => (((k % N.sqrt : ℕ) : ℤ), ((k / N.sqrt : ℕ) : ℤ))

lemma mem_rowS {N : ℕ} (hN : 1 ≤ N) (p : ℤ × ℤ) : p ∈ rowS N ↔
    0 ≤ p.1 ∧ p.1 < N.sqrt ∧ 0 ≤ p.2 ∧ p.1 + p.2 * N.sqrt < N := by
  have hw : 0 < N.sqrt := Nat.sqrt_pos.mpr hN
  unfold rowS
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    have h1 := Nat.mod_lt k hw
    have h2 := Nat.mod_add_div' k N.sqrt
    refine ⟨by positivity, Int.ofNat_lt.mpr h1, by positivity, ?_⟩
    dsimp only
    have : (((k % N.sqrt : ℕ) : ℤ) + ((k / N.sqrt : ℕ) : ℤ) * (N.sqrt : ℤ)) = (k : ℤ) := by
      exact_mod_cast h2
    rw [this]; exact_mod_cast hk
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h1
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h3
    rw [hi] at h2 h4
    rw [hj] at h4
    have h2' : i < N.sqrt := by exact_mod_cast h2
    have h4' : i + j * N.sqrt < N := by exact_mod_cast h4
    refine ⟨i + j * N.sqrt, Finset.mem_range.mpr h4', ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2', Nat.add_mul_div_right _ _ hw,
      Nat.div_eq_of_lt h2', zero_add]
    exact Prod.ext hi.symm hj.symm

lemma card_rowS (N : ℕ) : (rowS N).card = N := by
  unfold rowS
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro k l h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have h1' : k % N.sqrt = l % N.sqrt := Int.ofNat_inj.mp h1
  have h2' : k / N.sqrt = l / N.sqrt := Int.ofNat_inj.mp h2
  rw [← Nat.mod_add_div k N.sqrt, ← Nat.mod_add_div l N.sqrt, h1', h2']

lemma exits_rowS {N : ℕ} (hN : 1 ≤ N) :
    exits (rowS N) (1, 0) ≤ N.sqrt + 3 ∧ exits (rowS N) (0, 1) ≤ N.sqrt + 3 := by
  have hw : 0 < N.sqrt := Nat.sqrt_pos.mpr hN
  have hN2 : N < (N.sqrt + 1) * (N.sqrt + 1) := Nat.lt_succ_sqrt N
  set w := N.sqrt with hwdef
  have hz1 : ∀ p ∈ rowS N, p - (1, 0) ∉ rowS N → p.1 = 0 := by
    intro p hp hp'
    rw [mem_rowS hN, ← hwdef] at hp hp'
    obtain ⟨h1, h2, h3, h4⟩ := hp
    by_contra h
    have e1 : (p - (1, 0)).1 = p.1 - 1 := rfl
    have e2 : (p - (1, 0)).2 = p.2 := sub_zero _
    rw [e1, e2] at hp'
    exact hp' ⟨by omega, by omega, h3, by omega⟩
  have hz2 : ∀ p ∈ rowS N, p - (0, 1) ∉ rowS N → p.2 = 0 := by
    intro p hp hp'
    rw [mem_rowS hN, ← hwdef] at hp hp'
    obtain ⟨h1, h2, h3, h4⟩ := hp
    by_contra h
    have e1 : (p - (0, 1)).1 = p.1 := sub_zero _
    have e2 : (p - (0, 1)).2 = p.2 - 1 := rfl
    rw [e1, e2] at hp'
    refine hp' ⟨h1, h2, by omega, ?_⟩
    have : (p.2 - 1) * (w : ℤ) = p.2 * w - w := by ring
    rw [this]; omega
  have hb : ∀ p ∈ rowS N, 0 ≤ p.1 ∧ p.1 < w + 3 ∧ 0 ≤ p.2 ∧ p.2 < w + 3 := by
    intro p hp
    rw [mem_rowS hN, ← hwdef] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨h1, by omega, h3, ?_⟩
    by_contra h
    have h5 : ((w : ℤ) + 3) ≤ p.2 := by omega
    have h6 : ((w : ℤ) + 3) * w ≤ p.2 * w := mul_le_mul_of_nonneg_right h5 (by positivity)
    have h7 : (N : ℤ) < (w + 1) * (w + 1) := by exact_mod_cast hN2
    have h8 : (1 : ℤ) ≤ w := by exact_mod_cast hw
    nlinarith
  constructor
  · unfold exits
    have h1 : ((rowS N).filter fun p => p - (1, 0) ∉ rowS N).card ≤ (Finset.range (w + 3)).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.2.toNat) (fun p hp => ?_)
        (fun p hp q hq e => ?_)
      · obtain ⟨_, _, h3, h4⟩ := hb p (Finset.mem_filter.mp hp).1
        refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
        dsimp only; omega
      · have hp := Finset.mem_filter.mp hp
        have hq := Finset.mem_filter.mp hq
        have e' : p.2.toNat = q.2.toNat := e
        have := (hb p hp.1).2.2.1
        have := (hb q hq.1).2.2.1
        exact Prod.ext ((hz1 p hp.1 hp.2).trans (hz1 q hq.1 hq.2).symm) (by omega)
    rwa [Finset.card_range] at h1
  · unfold exits
    have h1 : ((rowS N).filter fun p => p - (0, 1) ∉ rowS N).card ≤ (Finset.range (w + 3)).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1.toNat) (fun p hp => ?_)
        (fun p hp q hq e => ?_)
      · obtain ⟨h3, h4, _, _⟩ := hb p (Finset.mem_filter.mp hp).1
        refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
        dsimp only; omega
      · have hp := Finset.mem_filter.mp hp
        have hq := Finset.mem_filter.mp hq
        have e' : p.1.toNat = q.1.toNat := e
        have := (hb p hp.1).1
        have := (hb q hq.1).1
        exact Prod.ext (by omega) ((hz2 p hp.1 hp.2).trans (hz2 q hq.1 hq.2).symm)
    rwa [Finset.card_range] at h1

/-! ### The excess of lattice pieces -/

lemma sq_triPoint {a : ℝ} (ha : 0 < a) (p q : ℤ × ℤ) :
    ‖triPoint a p - triPoint a q‖ ^ 2 / a ^ 2 = hexNat (p - q) := by
  rw [triPoint_sub, norm_triPoint_sq]; field_simp

lemma supN_sq_le (d : ℤ × ℤ) : 3 / 4 * (supN d : ℝ) ^ 2 ≤ hexNat d := by
  rw [hexNat_cast]
  have h1 : (supN d : ℝ) = |(d.1 : ℝ)| ∨ (supN d : ℝ) = |(d.2 : ℝ)| := by
    unfold supN
    rcases max_choice d.1.natAbs d.2.natAbs with h | h <;> rw [h]
    · left; rw [Nat.cast_natAbs, Int.cast_abs]
    · right; rw [Nat.cast_natAbs, Int.cast_abs]
  rcases h1 with h | h <;> rw [h, sq_abs]
  · nlinarith [sq_nonneg ((d.1 : ℝ) + 2 * d.2)]
  · nlinarith [sq_nonneg (2 * (d.1 : ℝ) + d.2)]

/-- The excess of a lattice piece is bounded by the exits. -/
lemma exc_sites_le (L : PowPair) {a : ℝ} (ha : 0 < a) {N : ℕ} (S : Finset (ℤ × ℤ))
    (e : Fin N ≃ S) {H : ℤ × ℤ → ℝ} (hH0 : ∀ d, 0 ≤ H d)
    (hH : ∀ d, d ≠ 0 → -L.v (hexNat d) ≤ H d) (hHs : Summable H) :
    L.exc (sq a fun i => triPoint a (e i).1) ≤ (∑' d, exits S d * H d) / 2 := by
  classical
  set G : ℤ × ℤ → ℝ := fun d => if d = 0 then 0 else L.v (hexNat d) with hG
  have hG' : ∀ p : NZ, G p.1 = L.v (hexNat p.1) := fun p => if_neg p.2
  obtain ⟨hGs, hGt⟩ := Local.tsum_nz (G := G) (if_pos rfl) (L.summable_v.congr fun p => (hG' p).symm)
  have h1 : ∑ i, ∑ j ∈ Finset.univ.erase i, L.v (sq a (fun i => triPoint a (e i).1) i j) =
      ∑ p ∈ S, ∑ q ∈ S, G (p - q) := by
    rw [← Finset.sum_coe_sort S (fun p => ∑ q ∈ S, G (p - q)),
      ← e.sum_comp (fun p : S => ∑ q ∈ S, G (p.1 - q))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort S (fun q => G ((e i).1 - q)),
      ← e.sum_comp (fun q : S => G ((e i).1 - q.1))]
    refine Eq.trans ?_ (Finset.sum_erase Finset.univ (a := i)
      (f := fun j => G ((e i).1 - (e j).1)) (by rw [sub_self]; exact if_pos rfl))
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : (e i).1 - (e j).1 ≠ 0 := sub_ne_zero.mpr fun h =>
      Finset.ne_of_mem_erase hj (e.injective (Subtype.ext h)).symm
    rw [hG]; dsimp only
    rw [if_neg hne, sq, sq_triPoint ha]
  have h2 : ∀ p ∈ S, ∑ q ∈ S, G (p - q) - ∑' d, G d ≤ ∑' d, if p - d ∉ S then H d else 0 := by
    intro p _
    have h3 : ∑ q ∈ S, G (p - q) = ∑' d, if p - d ∈ S then G d else 0 := by
      rw [← (Equiv.subLeft p).tsum_eq fun d => if p - d ∈ S then G d else 0]
      rw [tsum_eq_sum (s := S) fun q hq => by
        simp only [Equiv.subLeft_apply, sub_sub_cancel]; exact if_neg hq]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
      exact (if_pos hq).symm
    have s1 : Summable fun d => if p - d ∈ S then G d else 0 :=
      Summable.of_norm_bounded hGs.norm fun d => by split_ifs <;> simp
    have s2 : Summable fun d => if p - d ∉ S then H d else 0 :=
      Summable.of_norm_bounded hHs.norm fun d => by split_ifs <;> simp
    rw [h3, ← s1.tsum_sub hGs]
    refine Summable.tsum_le_tsum (fun d => ?_) (s1.sub hGs) s2
    by_cases h : p - d ∈ S
    · rw [if_pos h, if_neg (not_not.mpr h), sub_self]
    · rw [if_neg h, if_pos h, zero_sub]
      by_cases hd : d = 0
      · rw [hd]; simp [hG, hH0]
      · rw [hG]; dsimp only; rw [if_neg hd]; exact hH d hd
  have hN : N = S.card := by
    have := Fintype.card_congr e
    rwa [Fintype.card_fin, Fintype.card_coe] at this
  have h4 : ∑ p ∈ S, ∑' d, (if p - d ∉ S then H d else 0) = ∑' d, exits S d * H d := by
    rw [← Summable.tsum_finsetSum fun p _ =>
      Summable.of_norm_bounded hHs.norm fun d => by split_ifs <;> simp]
    refine tsum_congr fun d => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  unfold PowPair.exc
  rw [h1]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rw [← h4]
  have h5 := Finset.sum_le_sum h2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hN, hGt,
    tsum_congr hG'] at h5
  exact h5

/-- The excess of the pieces `rowS N`. -/
theorem exc_rows_le (L : PowPair) : ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ), 0 < a → ∀ N : ℕ, 2 ≤ N →
    ∀ e : Fin N ≃ rowS N, L.exc (sq a fun i => triPoint a (e i).1) ≤ C * surf (2 * L.q) N := by
  have hq := L.hq
  have hB := L.hB
  have hν : 2 < 2 * L.q := by linarith
  obtain ⟨C0, hC0, h0⟩ := sum_surf_le hν
  set c1 : ℝ := L.B * (3 / 4 : ℝ) ^ (-L.q) with hc1
  have hc1' : 0 < c1 := mul_pos hB (Real.rpow_pos_of_pos (by norm_num) _)
  have h2q : 0 < 2 * L.q - 2 := by linarith
  refine ⟨32 * c1 * ((1 + 1 / (2 * L.q - 2)) * C0), by positivity, fun a ha N hN e => ?_⟩
  set H : ℤ × ℤ → ℝ := fun d => L.B * (hexNat d : ℝ) ^ (-L.q) with hH
  have hH0 : ∀ d, 0 ≤ H d := fun d =>
    mul_nonneg hB.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hHz : H 0 = 0 := by
    rw [hH]; dsimp only
    rw [hexNat_zero', Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
  have hHs : Summable H := (Local.tsum_nz hHz ((summable_Zs hq).mul_left L.B)).1
  refine (exc_sites_le L ha _ e hH0 (fun d hd => ?_) hHs).trans ?_
  · have h1 := L.hA
    have h2 : 0 ≤ (hexNat d : ℝ) ^ (-L.p) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    unfold PowPair.v
    rw [hH]; dsimp only
    nlinarith
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  set r := Nat.sqrt N + 1 with hr
  have hsr : Real.sqrt N ≤ r := by
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' N).le
  have hs1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN1)
  have hsN : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hex : ∀ d, (exits (rowS N) d : ℝ) ≤ 8 * Real.sqrt N * (min (supN d) r : ℕ) := by
    intro d
    rcases le_total (supN d) r with h | h
    · rw [min_eq_left h]
      have h1 : (exits (rowS N) d : ℝ) ≤ 2 * supN d * (Nat.sqrt N + 3) := by
        exact_mod_cast exits_le _ (exits_rowS hN1).1 (exits_rowS hN1).2 d
      refine h1.trans ?_
      have h2 : ((Nat.sqrt N : ℕ) : ℝ) + 3 ≤ 4 * Real.sqrt N := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * supN d by positivity)
      linarith
    · rw [min_eq_right h]
      have h1 : (exits (rowS N) d : ℝ) ≤ N := by
        have := exits_le_card (rowS N) d
        rw [card_rowS] at this; exact_mod_cast this
      have h2 : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN0).symm
      have h3 := mul_le_mul_of_nonneg_left hsr (Real.sqrt_nonneg N)
      have h4 : 0 ≤ Real.sqrt N * r := by positivity
      linarith
  have hHle : ∀ d, d ≠ 0 → H d ≤ c1 * (supN d : ℝ) ^ (-(2 * L.q)) := by
    intro d hd
    have hk : 0 < (supN d : ℝ) := by
      have : supN d ≠ 0 := fun h => by
        unfold supN at h
        exact hd (Prod.ext (by simp; omega) (by simp; omega))
      exact_mod_cast Nat.pos_of_ne_zero this
    have h1 : (hexNat d : ℝ) ^ (-L.q) ≤ (3 / 4 * (supN d : ℝ) ^ 2) ^ (-L.q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (supN_sq_le d) (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hk.le,
      show ((2 : ℕ) : ℝ) * -L.q = -(2 * L.q) by push_cast; ring] at h1
    rw [hH, hc1, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hB.le
  set f : ℕ → ℝ := fun k => 8 * Real.sqrt N * (min k r : ℕ) * (c1 * (k : ℝ) ^ (-(2 * L.q))) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by
    have : (0 : ℝ) ≤ (k : ℝ) ^ (-(2 * L.q)) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    rw [hf]; positivity
  obtain ⟨_, hsum⟩ := tsum_box_le hf0 (g := fun d => exits (rowS N) d * H d)
    (fun d => mul_nonneg (Nat.cast_nonneg _) (hH0 d)) (by rw [hHz, mul_zero])
    (fun d hd => mul_le_mul (hex d) (hHle d hd) (hH0 d) (by positivity))
    (C := 64 * c1 * ((1 + 1 / (2 * L.q - 2)) * (C0 * surf (2 * L.q) N))) (fun M => by
      have e1 : ∀ k ∈ Finset.Icc 1 M, 8 * (k : ℝ) * f k = 64 * c1 * Real.sqrt N *
          ((min k r : ℕ) * (k : ℝ) ^ (1 - 2 * L.q)) := by
        intro k hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        rw [show 1 - 2 * L.q = -(2 * L.q) + 1 by ring, Real.rpow_add_one hk0.ne', hf]
        ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
      have h1 := sum_min_le hν r M
      have h2 := h0 N hN
      calc _ ≤ 64 * c1 * Real.sqrt N * ((1 + 1 / (2 * L.q - 2)) *
            ∑ j ∈ Finset.Icc 1 r, (j : ℝ) ^ (2 - 2 * L.q)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 64 * c1 * ((1 + 1 / (2 * L.q - 2)) *
            (Real.sqrt N * ∑ j ∈ Finset.Icc 1 r, (j : ℝ) ^ (2 - 2 * L.q))) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 ?_) (by positivity)
          positivity)
  linarith

/-! ### Consequences -/

lemma surf_div_tendsto {ν : ℝ} (hν : 2 < ν) :
    Tendsto (fun N : ℕ => surf ν N / N) atTop (𝓝 0) := by
  have hs : ∀ N : ℕ, 1 ≤ N → Real.sqrt N / N = (Real.sqrt N)⁻¹ := fun N hN => by
    have h0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 := Real.sqrt_pos.mpr h0
    rw [div_eq_iff h0.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ h1.ne', Real.mul_self_sqrt h0.le]
  have hsq : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  rcases lt_trichotomy ν 3 with h | h | h
  · have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(ν / 2 - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h0 : (0 : ℝ) < N := by exact_mod_cast hN
    unfold surf
    rw [if_pos h, ← Real.rpow_sub_one h0.ne']; congr 1; ring
  · subst h
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
    refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    unfold surf
    rw [if_neg (lt_irrefl _), if_pos rfl, Function.comp_apply, ← Real.sqrt_eq_rpow,
      mul_comm, mul_div_assoc, hs N hN, div_eq_mul_inv]
  · refine (tendsto_inv_atTop_zero.comp hsq).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    unfold surf
    rw [if_neg (by linarith), if_neg h.ne', hs N hN]; rfl

section

variable {m n : ℝ} (hn : 2 < n) (hm : n < m)

include hn hm

lemma minEnergy_ge (N : ℕ) : N * e m n ≤ minEnergy m n N := by
  have ha := spacing_pos hn hm
  refine le_csInf ?_ ?_
  · refine ⟨_, fun i => triPoint (spacing m n) ((i : ℕ), 0), fun i j h => ?_, rfl⟩
    have := triPoint_injective ha.ne' h
    simpa [Fin.ext_iff] using this
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := exc_nonneg (pair hn hm) (resc_injective ha hx)
    rw [← excess_resc hn hm hx] at h1
    unfold excess at h1
    dsimp only; linarith

lemma minEnergy_le {N : ℕ} {x : Fin N → Plane} (hx : Function.Injective x) :
    minEnergy m n N ≤ energy m n x := by
  refine csInf_le ⟨N * e m n, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 := exc_nonneg (pair hn hm) (resc_injective (spacing_pos hn hm) hy)
  rw [← excess_resc hn hm hy] at h1
  unfold excess at h1
  dsimp only; linarith

/-- The upper bound of Theorem 1.5. -/
theorem surface_upper : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    minEnergy m n N - N * e m n ≤ C * surf n N := by
  have ha := spacing_pos hn hm
  obtain ⟨C, hC, h⟩ := exc_rows_le (pair hn hm)
  refine ⟨C, hC, fun N hN => ?_⟩
  set e0 : Fin N ≃ rowS N := (finCongr (card_rowS N)).symm.trans (rowS N).equivFin.symm with he0
  have h1 := h _ ha N hN e0
  have hx : Function.Injective fun i => triPoint (spacing m n) (e0 i).1 := fun i j hij =>
    e0.injective (Subtype.ext (triPoint_injective ha.ne' hij))
  rw [← excess_eq hn hm hx] at h1
  have h2 := minEnergy_le hn hm hx
  have h3 : 2 * (pair hn hm).q = n := by unfold pair; dsimp only; ring
  rw [h3] at h1
  unfold excess at h1
  linarith

end

/-- Theorem 1.3 (a) for all exponents. -/
theorem groundStates : GroundStates := by
  intro m n hn hm
  refine ⟨fun N hN x hx => ?_, ?_⟩
  · have := excess_pos hn hm hN hx
    unfold excess at this; linarith
  · obtain ⟨C, hC, h⟩ := surface_upper hn hm
    have h1 : Tendsto (fun N : ℕ => e m n + C * (surf n N / N)) atTop (𝓝 (e m n + C * 0)) :=
      ((surf_div_tendsto hn).const_mul C).const_add _
    rw [mul_zero, add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have h0 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [le_div_iff₀ h0, mul_comm]; exact minEnergy_ge hn hm N
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have h0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rw [div_le_iff₀ h0, add_mul, mul_assoc, div_mul_cancel₀ _ h0.ne']
      linarith [h N hN]

end LJ.Gen
