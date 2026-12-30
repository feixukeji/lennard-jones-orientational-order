import LJ.Num.TauPos
import LJ.Num.TauRows

/-! The part of a solution coming from the nodes `n ≥ 13` (one-parameter family of profiles). -/

open Set
open scoped Real

namespace LJCheck

open LJ (jet extras)
open OAI.SharpPlanar (h Node X CardinalData positiveData residues S K)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

/-! ### Zero data -/

lemma K_zeroData (ell : ℕ) (s : ℝ) : K ⟨0, 0, 0, 0⟩ ell s = 0 := by
  have e : (⟨0, 0, 0, 0⟩ : CardinalData) = lcd (-1) ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ := by
    simp [lcd]
  have h := K_lcd (-1) ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ ell s
  rw [← e] at h
  linarith

lemma HJ_pos_zero (k : ℕ) (s : ℝ) : HJ (positiveData 0) (positiveData 0) k s = 0 := by
  have e : positiveData 0 = lcd (-1) (positiveData 0) (positiveData 0) := by
    simp [lcd, positiveData]
  have h := HJ_lcd (-1) (positiveData 0) (positiveData 0) (positiveData 0) (positiveData 0) k s
  rw [← e] at h
  linarith

lemma HJ_pos_neg (y1 y2 : X) (k : ℕ) (s : ℝ) :
    HJ (positiveData (-y1)) (positiveData (-y2)) k s =
      -HJ (positiveData y1) (positiveData y2) k s := by
  have e : ∀ y : X, positiveData (-y) = lcd (-1) (positiveData y) (positiveData 0) := fun y => by
    simp [lcd, positiveData]
  rw [e, e, HJ_lcd, HJ_pos_zero]; ring

/-! ### The bound for the data at the far nodes -/

/-- The jets `U` are tiny at the integers `n ≥ 13`. -/
def FarBound (U : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 13 ≤ n → |U 0 n| + |U 1 n| ≤ 245 / 10 ^ 12 * Real.exp (-2 * ((n : ℝ) - 13))

/-- Sums over the nodes of a function on `ℕ`. -/
lemma node_tsum_le {F : ℕ → ℝ} (h0 : ∀ n, 0 ≤ F n) (hs : Summable F) :
    Summable (fun n : Node => F n.val) ∧ ∑' n : Node, F n.val ≤ ∑' n, F n := by
  have h1 : Summable (fun n : Node => F n.val) :=
    hs.comp_injective (i := fun n : Node => n.val) Subtype.val_injective
  exact ⟨h1, Summable.tsum_le_tsum_of_inj (fun n : Node => n.val) Subtype.val_injective
    (fun _ _ => h0 _) (fun _ => le_rfl) h1 hs⟩

/-- A shifted geometric series. -/
lemma geom_shift {c r : ℝ} (hc : 0 < c) (hr : Real.exp (-c) ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => if 13 ≤ n then Real.exp (-c * ((n : ℝ) - 13)) else 0) ∧
      ∑' n : ℕ, (if 13 ≤ n then Real.exp (-c * ((n : ℝ) - 13)) else 0) ≤ (1 - r)⁻¹ := by
  have h0 := (Real.exp_pos (-c)).le
  have hlt : Real.exp (-c) < 1 := hr.trans_lt hr1
  have hg := summable_geometric_of_lt_one h0 hlt
  have e : ∀ k : ℕ, (if 13 ≤ k + 13 then Real.exp (-c * (((k + 13 : ℕ) : ℝ) - 13)) else 0) =
      Real.exp (-c) ^ k := fun k => by
    rw [if_pos (by omega), ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hs : Summable (fun n : ℕ => if 13 ≤ n then Real.exp (-c * ((n : ℝ) - 13)) else 0) :=
    (summable_nat_add_iff 13).mp (hg.congr fun k => (e k).symm)
  refine ⟨hs, ?_⟩
  have h1 := hs.sum_add_tsum_nat_add 13
  rw [Finset.sum_eq_zero (fun n hn => if_neg (by have := Finset.mem_range.mp hn; omega)),
    zero_add] at h1
  rw [← h1, tsum_congr e, tsum_geometric_of_lt_one h0 hlt]
  exact inv_anti₀ (by linarith) (by linarith)

/-- The solution whose data are the values of `U` at the nodes `n ≥ 13`. -/
theorem exists_far {Ap Am : Fv →ₗ[ℝ] Fv} (hA : BlockOk Ap Am) {U : ℕ → ℝ → ℝ} (hU : FarBound U) :
    ∃ y : X × X, ‖y.1‖ ≤ 4 / 10 ^ 8 ∧ ‖y.2‖ ≤ 4 / 10 ^ 8 ∧ ∀ n : Node, ∀ k < 2,
      HJ (positiveData y.1) (positiveData y.2) k n.val = (if n.val ≤ 12 then 0 else U k n.val) ∧
      HJ (positiveData y.2) (positiveData y.1) k n.val = 0 := by
  set u : ℕ → ℝ → ℝ := fun k s => if s ≤ 12 then 0 else U k s with hu
  have u_nat : ∀ (k n : ℕ), u k n = if n ≤ 12 then 0 else U k n := fun k n => by
    rw [hu]; dsimp only
    refine if_congr ?_ rfl rfl
    exact_mod_cast Iff.rfl
  have hub : ∀ n : ℕ, |u 0 n| + |u 1 n| ≤
      if 13 ≤ n then 245 / 10 ^ 12 * Real.exp (-2 * ((n : ℝ) - 13)) else 0 := fun n => by
    rw [u_nat, u_nat]
    by_cases hn : n ≤ 12
    · rw [if_pos hn, if_pos hn, if_neg (by omega)]; simp
    · rw [if_neg hn, if_neg hn, if_pos (by omega)]; exact hU n (by omega)
  have hub2 : ∀ n : ℕ, |u 0 n| + |u 1 n| ≤ 245 / 10 ^ 12 * Real.exp 26 * Real.exp (-2 * (n : ℝ)) :=
    fun n => by
      refine (hub n).trans ?_
      split
      · rw [mul_assoc, ← Real.exp_add]
        exact le_of_eq (by congr 2; ring)
      · positivity
  have hm1 : Memℓp (jet (u 0) (u 1)) 1 :=
    LJ.memℓp_jet (c := 2) (A := 245 / 10 ^ 12 * Real.exp 26) (by norm_num) (by positivity)
      (fun n => (le_add_of_nonneg_right (abs_nonneg _)).trans (hub2 n.val))
      (fun n => (le_add_of_nonneg_left (abs_nonneg _)).trans (hub2 n.val))
  have hz : ∀ ni, jet (fun _ => 0) (fun _ => 0) ni = 0 := fun ni => by
    unfold jet; split <;> simp
  have hm2 : Memℓp (jet (fun _ => 0) (fun _ => 0)) 1 := by
    have : jet (fun _ => 0) (fun _ => 0) = 0 := funext hz
    rw [this]; exact zero_memℓp
  obtain ⟨y, h1, h2⟩ := exists_sol hA hm1 hm2
  have h2' : ∀ ni : Node × Bool, y.2 ni - S y.1 ni = 0 := fun ni => (h2 ni).trans (hz ni)
  -- the sums over the nodes
  have hF0 : ∀ n : ℕ, 0 ≤ |u 0 n| + |u 1 n| := fun n => by positivity
  obtain ⟨g1, g2⟩ := geom_shift (c := 2) (r := 1 / 7) (by norm_num) (by
    have h3 : (7 : ℝ) ≤ Real.exp 2 := by
      have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      have := Real.exp_one_gt_d9
      nlinarith
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h3) (by norm_num)
  obtain ⟨g3, g4⟩ := geom_shift (c := 1) (r := 1 / 2) (by norm_num) (by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith)) (by norm_num)
  have hFs : Summable fun n : ℕ => |u 0 n| + |u 1 n| := by
    refine Summable.of_nonneg_of_le hF0 (fun n => (hub n).trans (le_of_eq ?_))
      (g1.mul_left (245 / 10 ^ 12))
    rw [mul_ite, mul_zero]
  have hsa : Summable fun n : ℕ => if n ≤ 276 then |u 0 n| + |u 1 n| else 0 :=
    Summable.of_nonneg_of_le (fun n => by split <;> [exact hF0 n; exact le_rfl])
      (fun n => by split <;> [exact le_rfl; exact hF0 n]) hFs
  have hsb : Summable fun n : ℕ => if n ≤ 276 then 0 else |u 0 n| + |u 1 n| :=
    Summable.of_nonneg_of_le (fun n => by split <;> [exact le_rfl; exact hF0 n])
      (fun n => by split <;> [exact hF0 n; exact le_rfl]) hFs
  have na := node_tsum_le (fun n => by split <;> [exact hF0 n; exact le_rfl]) hsa
  have nb := node_tsum_le (fun n => by split <;> [exact le_rfl; exact hF0 n]) hsb
  have ha : ∑' n : ℕ, (if n ≤ 276 then |u 0 n| + |u 1 n| else 0) ≤
      245 / 10 ^ 12 * (1 - 1 / 7)⁻¹ := by
    have h3 := Summable.tsum_le_tsum (fun n : ℕ => show (if n ≤ 276 then |u 0 n| + |u 1 n| else 0) ≤
      245 / 10 ^ 12 * (if 13 ≤ n then Real.exp (-2 * ((n : ℝ) - 13)) else 0) from by
        rw [mul_ite, mul_zero]
        split
        · exact hub n
        · split <;> positivity) hsa (g1.mul_left _)
    rw [tsum_mul_left] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left g2 (by norm_num))
  have hb : ∑' n : ℕ, (if n ≤ 276 then 0 else |u 0 n| + |u 1 n|) ≤
      245 / 10 ^ 12 * (1 / 10 ^ 20) * (1 - 1 / 2)⁻¹ := by
    have h3 := Summable.tsum_le_tsum (fun n : ℕ => show (if n ≤ 276 then 0 else |u 0 n| + |u 1 n|) ≤
      245 / 10 ^ 12 * (1 / 10 ^ 20) * (if 13 ≤ n then Real.exp (-1 * ((n : ℝ) - 13)) else 0) from by
        split
        · split <;> positivity
        · rename_i hn
          refine (hub n).trans ?_
          rw [if_pos (by omega), if_pos (by omega), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hn' : (277 : ℝ) ≤ n := by exact_mod_cast (by omega : 277 ≤ n)
          have h4 : Real.exp (-2 * ((n : ℝ) - 13)) ≤ Real.exp (-1 * 100) *
              Real.exp (-1 * ((n : ℝ) - 13)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          refine h4.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          have e : Real.exp (-1 * 100) = (Real.exp 1 ^ 100)⁻¹ := by
            rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
          rw [e, one_div]
          refine inv_anti₀ (by norm_num) ?_
          have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h5 100)) hsb (g3.mul_left _)
    rw [tsum_mul_left] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left g4 (by norm_num))
  have hy := far_norm hA h1 h2' (na.2.trans ha) na.1 (nb.2.trans hb) nb.1
  have hy' : ‖y‖ ≤ 4 / 10 ^ 8 := hy.trans (by norm_num)
  refine ⟨y, (norm_fst_le y).trans hy', (norm_snd_le y).trans hy', fun n k hk => ?_⟩
  have i1 := LJ.interpolation_of_eq (positiveData y.1) (positiveData y.2) (u 0) (u 1) (fun ni => by
    refine (h1 ni).trans ?_
    unfold jet extras positiveData
    simp only [K_zeroData, sub_zero]) n
  have i2 := LJ.interpolation_of_eq (positiveData y.2) (positiveData y.1) (fun _ => 0) (fun _ => 0)
    (fun ni => by
      refine (h2 ni).trans ?_
      unfold jet extras positiveData
      simp only [K_zeroData, sub_zero]) n
  rw [← u_nat]
  interval_cases k
  · rw [HJ_zero, HJ_zero]; exact ⟨i1.1, i2.1⟩
  · rw [HJ_one, HJ_one]; exact ⟨i1.2, i2.2⟩

/-! ### The combinations at the nodes -/

lemma combJ_node {x : ℕ → X × X} (hx : IsFund x) {co : List (ℕ × ℝ)} (hco : ∀ p ∈ co, p.1 < 30)
    {k : ℕ} (hk : k < 2) (n : Node) :
    combJ x co k n.val = combR co fun f => tgtR f k n.val := by
  unfold combJ combR
  congr 1
  exact List.map_congr_left fun p hp => by rw [hx.node (hco p hp) hk n]

lemma node_small {m : ℕ} (hm : m % 12 ∈ residues) (h0 : 0 < m) (h12 : m ≤ 12) :
    m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 7 ∨ m = 9 ∨ m = 12 := by
  simp only [OAI.SharpPlanar.residues, Finset.mem_insert, Finset.mem_singleton] at hm
  omega

/-- The values and slopes of the first list at the nodes. -/
lemma combJ_coP {x : ℕ → X × X} (hx : IsFund x) (d v : ℕ → ℝ) {V : ℕ → ℕ → ℝ}
    (hv : ∀ i < 12, v i = V (i % 2) (tauNode (i / 2))) {k : ℕ} (hk : k < 2) (n : Node) :
    combJ x (coP d v) k n.val = if n.val ≤ 12 then V k n.val else 0 := by
  rw [combJ_node hx (by simp [coP]) hk n]
  have H : ∀ f, tgtR f k (n.val : ℝ) = if tgtInd f n.val k then 1 else 0 := fun f => tgtR_nat f k _
  simp only [H]
  obtain ⟨m, hm0, hmr⟩ := n
  dsimp only
  by_cases h12 : m ≤ 12
  · rw [if_pos h12]
    have e0 := hv 0 (by norm_num)
    have e1 := hv 1 (by norm_num)
    have e2 := hv 2 (by norm_num)
    have e3 := hv 3 (by norm_num)
    have e4 := hv 4 (by norm_num)
    have e5 := hv 5 (by norm_num)
    have e6 := hv 6 (by norm_num)
    have e7 := hv 7 (by norm_num)
    have e8 := hv 8 (by norm_num)
    have e9 := hv 9 (by norm_num)
    have e10 := hv 10 (by norm_num)
    have e11 := hv 11 (by norm_num)
    rcases node_small hmr hm0 h12 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    interval_cases k <;>
    · unfold combR coP
      simp [tgtInd, tauNode] at *
      first | assumption | (symm; assumption) | linarith
  · rw [if_neg h12]
    unfold combR coP
    have h13 : ∀ f, tgtInd f m k = false := fun f => by
      have h := tgtR_far f k (m := m) (by omega)
      rw [tgtR_nat] at h
      by_contra hc
      rw [Bool.not_eq_false] at hc
      rw [if_pos hc] at h
      exact one_ne_zero h
    simp [h13]

lemma combJ_coQ {x : ℕ → X × X} (hx : IsFund x) (d v : ℕ → ℝ) {k : ℕ} (hk : k < 2) (n : Node) :
    combJ x (coQ d v) k n.val = 0 := by
  rw [combJ_node hx (by simp [coQ]) hk n]
  have H : ∀ f, tgtR f k (n.val : ℝ) = if tgtInd f n.val k then 1 else 0 := fun f => tgtR_nat f k _
  simp only [H]
  unfold combR coQ
  simp [tgtInd]

/-! ### The targets are tiny at the far nodes -/

lemma pi_h_bounds : 125663 / 100000 ≤ π * h ∧ π * h ≤ 125664 / 100000 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  unfold OAI.SharpPlanar.h
  constructor <;> linarith

lemma tgJ_one (t A B s : ℝ) : tgJ t A B 0 1 s =
    Real.exp (π * h * s - t * (s - 1)) * ((π * h - t) * (A + (s - 1) * B) + B) := by
  simp [tgJ, eJ]; ring

lemma tgJ_two (t A B s : ℝ) : 2 * tgJ t A B 0 2 s =
    Real.exp (π * h * s - t * (s - 1)) *
      ((π * h - t) ^ 2 * (A + (s - 1) * B) + 2 * (π * h - t) * B) := by
  simp [tgJ, eJ, Nat.factorial]; ring

lemma farBound_tgJ {t A B : ℝ} (ht : 36269 / 10000 ≤ t) (hA : |A| ≤ 11 / 10)
    (hB : |B| ≤ 1003 / 1000 * t) : FarBound (tgJ t A B 0) := by
  intro n hn
  obtain ⟨ha1, ha2⟩ := pi_h_bounds
  set a := π * h with ha
  have hn' : (13 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨y, hy⟩ : ∃ y : ℝ, (n : ℝ) = 13 + y := ⟨n - 13, by ring⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, t = 36269 / 10000 + r := ⟨t - 36269 / 10000, by ring⟩
  have hy0 : 0 ≤ y := by linarith
  have hr0 : 0 ≤ r := by linarith
  rw [tgJ_zero, tgJ_one, ← ha, hy]
  set E := Real.exp (a * (13 + y) - t * (13 + y - 1)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hq : |A + (13 + y - 1) * B| ≤ 11 / 10 + (12 + y) * (1003 / 1000 * t) := by
    refine (abs_add_le _ _).trans (add_le_add hA ?_)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 13 + y - 1)]
    exact (mul_le_mul_of_nonneg_left hB (by linarith)).trans (le_of_eq (by ring))
  have h1 : |E * (A + (13 + y - 1) * B + (13 + y - 1) * (13 + y - 1) * 0)| +
      |E * ((a - t) * (A + (13 + y - 1) * B) + B)| ≤
      E * ((1 + (t - a)) * (11 / 10 + (12 + y) * (1003 / 1000 * t)) + 1003 / 1000 * t) := by
    rw [mul_zero, add_zero, abs_mul, abs_mul, abs_of_pos hE0, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hE0.le
    have h2 : |(a - t) * (A + (13 + y - 1) * B) + B| ≤
        (t - a) * (11 / 10 + (12 + y) * (1003 / 1000 * t)) + 1003 / 1000 * t := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hB)
      rw [abs_mul, abs_of_nonpos (by linarith : a - t ≤ 0), neg_sub]
      exact mul_le_mul_of_nonneg_left hq (by linarith)
    linarith
  refine h1.trans ?_
  have h3 : (1 + (t - a)) * (11 / 10 + (12 + y) * (1003 / 1000 * t)) + 1003 / 1000 * t ≤
      1546 / 10 * ((1 + r) ^ 2 * (1 + y / 12)) := by
    have h4 : (1 + (t - a)) ≤ 33704 / 10000 * (1 + r) := by rw [hr]; linarith
    have h5 : 11 / 10 + (12 + y) * (1003 / 1000 * t) ≤ 44754 / 1000 * ((1 + r) * (1 + y / 12)) := by
      rw [hr]
      nlinarith [mul_nonneg hy0 hr0]
    have h6 := mul_le_mul h4 h5 (by positivity) (by positivity)
    have h7 : 1003 / 1000 * t ≤ 3638 / 1000 * ((1 + r) ^ 2 * (1 + y / 12)) := by
      rw [hr]
      nlinarith [mul_nonneg hy0 hr0, mul_nonneg hy0 (sq_nonneg (1 + r)), sq_nonneg r]
    have e : 33704 / 10000 * (1 + r) * (44754 / 1000 * ((1 + r) * (1 + y / 12))) =
        33704 / 10000 * (44754 / 1000) * ((1 + r) ^ 2 * (1 + y / 12)) := by ring
    rw [e] at h6
    have h8 : 0 ≤ (1 + r) ^ 2 * (1 + y / 12) := by positivity
    nlinarith
  refine (mul_le_mul_of_nonneg_left h3 hE0.le).trans ?_
  have h9 : (1 + r) ^ 2 * (1 + y / 12) ≤ Real.exp (2 * r + y / 12) := by
    have b1 := Real.add_one_le_exp r
    have b2 := Real.add_one_le_exp (y / 12)
    rw [Real.exp_add, two_mul, Real.exp_add]
    refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h10 : E * Real.exp (2 * r + y / 12) ≤ Real.exp (-(27186 / 1000)) * Real.exp (-2 * y) := by
    rw [hE, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hr]
    nlinarith [mul_nonneg hy0 hr0]
  have h11 : Real.exp (-(27186 / 1000)) ≤ 1561 / 10 ^ 15 := by
    have e : Real.exp (-(27186 / 1000)) = (Real.exp 1 ^ 27)⁻¹ * (Real.exp (186 / 1000))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]; norm_num
    have h12 : (271828182 / 100000000 : ℝ) ^ 27 ≤ Real.exp 1 ^ 27 :=
      pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) Real.exp_one_gt_d9.le) 27
    have h13 : (12044 / 10000 : ℝ) ≤ Real.exp (186 / 1000) := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 186 / 1000 by norm_num) 5
      refine le_trans ?_ this
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [e, ← mul_inv]
    refine inv_le_of_inv_le₀ (by norm_num) (le_trans ?_ (mul_le_mul h12 h13 (by norm_num)
      (by positivity)))
    norm_num
  calc E * (1546 / 10 * ((1 + r) ^ 2 * (1 + y / 12)))
      ≤ E * (1546 / 10 * Real.exp (2 * r + y / 12)) := by gcongr
    _ = 1546 / 10 * (E * Real.exp (2 * r + y / 12)) := by ring
    _ ≤ 1546 / 10 * (1561 / 10 ^ 15 * Real.exp (-2 * y)) := by
        refine mul_le_mul_of_nonneg_left (h10.trans ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right h11 (Real.exp_pos _).le
    _ ≤ 245 / 10 ^ 12 * Real.exp (-2 * (13 + y - 13)) := by
        rw [show 13 + y - 13 = y by ring]
        have := Real.exp_pos (-2 * y)
        nlinarith

end LJCheck
