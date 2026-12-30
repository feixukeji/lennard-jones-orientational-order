import LJ.Num.TauPieces

/-! The unbounded piece `t ≥ 8` of the direct profiles (one-parameter family of profiles). -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (h Node X CardinalData positiveData residues)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

lemma exp_a_bounds : 35 / 10 ≤ Real.exp (π * h) ∧ Real.exp (π * h) ≤ 3514 / 1000 := by
  obtain ⟨ha1, ha2⟩ := pi_h_bounds
  constructor
  · refine le_trans ?_ (Real.exp_le_exp.mpr ha1)
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine (Real.exp_le_exp.mpr ha2).trans ?_
    have h1 := Real.exp_bound' (x := 25664 / 100000) (by norm_num) (by norm_num) (n := 6)
      (by norm_num)
    have e : Real.exp (125664 / 100000) = Real.exp 1 * Real.exp (25664 / 100000) := by
      rw [← Real.exp_add]; norm_num
    rw [e]
    refine (mul_le_mul Real.exp_one_lt_d9.le h1 (Real.exp_pos _).le (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `e^{-(n + r)} ≤ 2.71828⁻ⁿ / (1 + r + r²/2)`. -/
lemma exp_neg_split (n : ℕ) {r y : ℝ} (hr : 0 ≤ r) (hy : y = n + r) :
    Real.exp (-y) ≤ ((271828 / 100000 : ℝ) ^ n)⁻¹ * (1 + r + r ^ 2 / 2)⁻¹ := by
  have e : Real.exp (-y) = Real.exp (-(n : ℝ)) * Real.exp (-r) := by
    rw [← Real.exp_add, hy]; congr 1; ring
  rw [e]
  refine mul_le_mul (exp_neg_nat n) ?_ (Real.exp_pos _).le (by positivity)
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (Real.quadratic_le_exp_of_nonneg hr)

/-- The scaled targets. -/
lemma tgJ_val (t A B x : ℝ) : tgJ t A B 0 0 (1 + x) =
    Real.exp (π * h) * (Real.exp ((π * h - t) * x) * (A + x * B)) := by
  rw [tgJ_zero, ← mul_assoc, ← Real.exp_add]
  congr 1
  · congr 1; ring
  · ring

lemma dir_core {t x : ℝ} (ht : 8 ≤ t) (hx : -1 ≤ x) :
    Real.exp (-t * x) * (1 + t * x) ≤ Real.exp (-8 * x) * (1 + 8 * x) := by
  have e : Real.exp (-8 * x) = Real.exp (-t * x) * Real.exp ((t - 8) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rcases le_or_gt 0 (1 + 8 * x) with h | h
  · have h1 := Real.add_one_le_exp ((t - 8) * x)
    have h2 := mul_le_mul_of_nonneg_right h1 h
    have h3 : 0 ≤ (t - 8) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  · have h1 : Real.exp ((t - 8) * x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - Real.exp ((t - 8) * x)) * (-(1 + 8 * x)) :=
      mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (t - 8) * (-x) := mul_nonneg (by linarith) (by linarith)
    nlinarith

section dir

variable {t ε : ℝ} (ht : 8 ≤ t) (h0 : 0 ≤ ε) (h1 : ε ≤ 55 / 10 ^ 7) (h2 : t * ε ≤ 44 / 10 ^ 6)

include ht h0 h1 h2

lemma dir_trueTgt : TrueTgt 0 false (tgJ 8 (-1) (-8) 0) (1 / 100) (tgJ t (-1 + ε) (-t) 0) := by
  obtain ⟨ha1, ha2⟩ := pi_h_bounds
  have main : ∀ x : ℝ, -1 ≤ x → tgJ 8 (-1) (-8) 0 0 (1 + x) +
      Real.exp (π * h) * (ε * Real.exp ((π * h - t) * x)) ≤ tgJ t (-1 + ε) (-t) 0 0 (1 + x) := by
    intro x hx
    rw [tgJ_val, tgJ_val, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h3 := mul_le_mul_of_nonneg_left (dir_core ht hx) (Real.exp_pos (π * h * x)).le
    have e1 : Real.exp ((π * h - t) * x) = Real.exp (π * h * x) * Real.exp (-t * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp ((π * h - 8) * x) = Real.exp (π * h * x) * Real.exp (-8 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2]
    linarith
  refine ⟨isJet_tgJ _ _ _ _, fun s hs _ => ?_, fun s hs => ?_, fun s hs => ?_,
    fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  · have h3 := main (s - 1) (by linarith)
    rw [add_sub_cancel] at h3
    have : 0 ≤ Real.exp (π * h) * (ε * Real.exp ((π * h - t) * (s - 1))) := by positivity
    linarith
  · have h3 := main (s - 1) (by linarith [(abs_le.mp hs).1])
    rw [add_sub_cancel] at h3
    have e1 : tgJ t (-1 + ε) (-t) 0 0 1 - tgJ 8 (-1) (-8) 0 0 1 = Real.exp (π * h) * ε := by
      rw [tgJ_zero, tgJ_zero]; simp; ring
    have e2 : tgJ t (-1 + ε) (-t) 0 1 1 - tgJ 8 (-1) (-8) 0 1 1 =
        Real.exp (π * h) * (ε * (π * h - t)) := by
      rw [tgJ_one, tgJ_one]; simp; ring
    rw [e1, e2]
    have h4 := Real.add_one_le_exp ((π * h - t) * (s - 1))
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h0)
      (Real.exp_pos (π * h)).le
    linarith
  · rw [if_neg (by simp), tgJ_two]
    set a := π * h
    obtain ⟨y, rfl⟩ : ∃ y : ℝ, s = 23 / 8 + y := ⟨s - 23 / 8, by ring⟩
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, t = 8 + r := ⟨t - 8, by ring⟩
    have hy : 0 ≤ y := by linarith
    have hr : 0 ≤ r := by linarith
    have hyr := mul_nonneg hy hr
    set E := Real.exp (a * (23 / 8 + y) - (8 + r) * (23 / 8 + y - 1)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    -- lower bound for the polynomial
    have p1 : -((8 + r - a) ^ 2 * (16 * ((1 + y / 2) * (1 + r / 8)))) ≤
        (a - (8 + r)) ^ 2 * (-1 + ε + (23 / 8 + y - 1) * -(8 + r)) +
          2 * (a - (8 + r)) * -(8 + r) := by
      have q1 : 1 - ε + (15 / 8 + y) * (8 + r) ≤ 16 * ((1 + y / 2) * (1 + r / 8)) := by nlinarith
      have q2 := mul_le_mul_of_nonneg_left q1 (sq_nonneg (8 + r - a))
      have q3 : 0 ≤ 2 * (8 + r - a) * (8 + r) := by
        have : 0 ≤ 8 + r - a := by linarith
        positivity
      nlinarith
    have p2 : (8 + r - a) ^ 2 * (16 * ((1 + y / 2) * (1 + r / 8))) ≤
        72772 / 100 * Real.exp (3 / 10 * r + y / 2 + r / 8) := by
      have b1 : 8 + r - a ≤ 67434 / 10000 * Real.exp (15 / 100 * r) := by
        have := Real.add_one_le_exp (15 / 100 * r)
        linarith
      have b2 := pow_le_pow_left₀ (by linarith : 0 ≤ 8 + r - a) b1 2
      have b3 := Real.add_one_le_exp (y / 2)
      have b4 := Real.add_one_le_exp (r / 8)
      have b5 := mul_le_mul (by linarith : 1 + y / 2 ≤ Real.exp (y / 2))
        (by linarith : 1 + r / 8 ≤ Real.exp (r / 8)) (by positivity) (Real.exp_pos _).le
      have e3 : Real.exp (3 / 10 * r + y / 2 + r / 8) =
          Real.exp (15 / 100 * r) ^ 2 * (Real.exp (y / 2) * Real.exp (r / 8)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      have b6 := mul_le_mul b2 b5 (by positivity) (by positivity)
      rw [e3]
      have : 0 ≤ Real.exp (15 / 100 * r) ^ 2 * (Real.exp (y / 2) * Real.exp (r / 8)) := by positivity
      nlinarith
    have p3 : E * Real.exp (3 / 10 * r + y / 2 + r / 8) ≤ Real.exp (-(11387 / 1000)) := by
      rw [hE, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have p4 : Real.exp (-(11387 / 1000)) ≤ 135 / 10 ^ 7 :=
      (exp_neg_split 11 (r := 387 / 1000) (by norm_num) (by norm_num)).trans (by norm_num)
    have p5 := mul_le_mul_of_nonneg_left p1 hE0.le
    have p6 := mul_le_mul_of_nonneg_left p2 hE0.le
    nlinarith

lemma dir_node_one : |tgJ t (-1 + ε) (-t) 0 0 1 + Real.exp (π * h)| ≤ 1 / 40000 ∧
    |tgJ t (-1 + ε) (-t) 0 1 1 + π * h * Real.exp (π * h)| ≤ 1 / 5000 := by
  obtain ⟨ha1, ha2⟩ := pi_h_bounds
  obtain ⟨b1, b2⟩ := exp_a_bounds
  have e1 : tgJ t (-1 + ε) (-t) 0 0 1 + Real.exp (π * h) = Real.exp (π * h) * ε := by
    rw [tgJ_zero]; simp; ring
  have e2 : tgJ t (-1 + ε) (-t) 0 1 1 + π * h * Real.exp (π * h) =
      -(Real.exp (π * h) * (ε * (t - π * h))) := by
    rw [tgJ_one]; simp; ring
  have h3 : 0 ≤ ε * (t - π * h) := mul_nonneg h0 (by linarith)
  have h4 : ε * (t - π * h) ≤ 44 / 10 ^ 6 := by nlinarith
  rw [e1, e2, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  constructor <;> nlinarith

lemma dir_node_three : |tgJ t (-1 + ε) (-t) 0 0 3| ≤ 1 / 10000 ∧
    |tgJ t (-1 + ε) (-t) 0 1 3| ≤ 1 / 1500 := by
  obtain ⟨ha1, ha2⟩ := pi_h_bounds
  rw [tgJ_zero, tgJ_one]
  set a := π * h
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, t = 8 + r := ⟨t - 8, by ring⟩
  have hr : 0 ≤ r := by linarith
  set E := Real.exp (a * 3 - (8 + r) * (3 - 1)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hX := Real.quadratic_le_exp_of_nonneg (x := 2 * r) (by linarith)
  set X := Real.exp (2 * r)
  have hEX : E * X ≤ 49 / 10 ^ 7 := by
    have : E * X ≤ Real.exp (-(1223 / 100)) := by
      rw [hE, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    exact this.trans ((exp_neg_split 12 (r := 23 / 100) (by norm_num) (by norm_num)).trans
      (by norm_num))
  constructor
  · rw [abs_mul, abs_of_pos hE0]
    have h3 : |-1 + ε + (3 - 1) * -(8 + r) + (3 - 1) * (3 - 1) * 0| ≤ 17 * X := by
      rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ E * (17 * X) := mul_le_mul_of_nonneg_left h3 hE0.le
      _ = 17 * (E * X) := by ring
      _ ≤ _ := by linarith
  · rw [abs_mul, abs_of_pos hE0]
    have h3 : |(a - (8 + r)) * (-1 + ε + (3 - 1) * -(8 + r)) + -(8 + r)| ≤ 1067 / 10 * X := by
      have h4 : 0 ≤ (8 + r - a) * ε := mul_nonneg (by linarith) h0
      have h5 : (8 + r - a) * ε ≤ 44 / 10 ^ 6 := by nlinarith
      have h6 : 0 ≤ r * (a - 125663 / 100000) := mul_nonneg hr (by linarith)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg r]
    calc _ ≤ E * (1067 / 10 * X) := mul_le_mul_of_nonneg_left h3 hE0.le
      _ = 1067 / 10 * (E * X) := by ring
      _ ≤ _ := by linarith

lemma dir_node_far {s : ℝ} (hs : 4 ≤ s) {k : ℕ} (hk : k < 2) :
    |tgJ t (-1 + ε) (-t) 0 k s| ≤ 1 / 10000 := by
  obtain ⟨ha1, ha2⟩ := pi_h_bounds
  have key : ∀ q : ℝ, |q| ≤ t * (2 + t * (s - 1)) →
      |Real.exp (π * h * s - t * (s - 1)) * q| ≤ 1 / 10000 := by
    intro q hq
    set a := π * h
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, t = 8 + r := ⟨t - 8, by ring⟩
    obtain ⟨y, rfl⟩ : ∃ y : ℝ, s = 4 + y := ⟨s - 4, by ring⟩
    have hr : 0 ≤ r := by linarith
    have hy : 0 ≤ y := by linarith
    have hyr := mul_nonneg hy hr
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h3 : (8 + r) * (2 + (8 + r) * (4 + y - 1)) ≤ 208 * Real.exp (r / 4 + y / 3) := by
      have b1 := Real.add_one_le_exp (r / 8)
      have b2 := Real.add_one_le_exp (y / 3)
      have b3 := pow_le_pow_left₀ (by positivity) b1 2
      have b4 := mul_le_mul b3 b2 (by positivity) (by positivity)
      have e : Real.exp (r / 4 + y / 3) = Real.exp (r / 8) ^ 2 * Real.exp (y / 3) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      rw [e]
      nlinarith [mul_nonneg hyr hr]
    have h4 : Real.exp (a * (4 + y) - (8 + r) * (4 + y - 1)) * Real.exp (r / 4 + y / 3) ≤
        Real.exp (-((18 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
    have h5 : Real.exp (-((18 : ℕ) : ℝ)) ≤ 1 / 10 ^ 7 := (exp_neg_nat 18).trans (by norm_num)
    have h6 := mul_le_mul_of_nonneg_left (hq.trans h3)
      (Real.exp_pos (a * (4 + y) - (8 + r) * (4 + y - 1))).le
    nlinarith
  have hts : 0 ≤ t * (s - 1) := mul_nonneg (by linarith) (by linarith)
  interval_cases k
  · rw [tgJ_zero]
    refine key _ ?_
    rw [abs_le]; constructor <;> nlinarith
  · rw [tgJ_one]
    refine key _ ?_
    have h3 : |-1 + ε + (s - 1) * -t| ≤ 1 + t * (s - 1) := by
      rw [abs_le]; constructor <;> nlinarith
    have h4 : |(π * h - t) * (-1 + ε + (s - 1) * -t)| ≤ t * (1 + t * (s - 1)) := by
      rw [abs_mul]
      refine mul_le_mul ?_ h3 (abs_nonneg _) (by linarith)
      rw [abs_le]; constructor <;> linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ t)]
    linarith

end dir

lemma mem_ball0 {q : ℕ} (hq : 0 < q) {v : ℝ} (hv : |v| ≤ 1 / q) : (ball0 q).Mem v := by
  unfold ball0
  refine RB.mem_widen _ RB.mem_zero ?_
  have h1 := RB.le_hi (RB.mem_ofFrac 1 hq)
  rw [sub_zero]
  have h2 : (((RB.ofFrac 1 q).hi : ℤ) : ℝ) ≤ ((RB.ofFrac 1 q).hi.toNat : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans (le_trans (le_of_eq ?_) (h1.trans h2))
  norm_num

lemma mem_ea : (rbexp pthR).Mem (Real.exp (π * h)) := mem_rbexp mem_pthT

/-- The target of the end piece. -/
def endT : Tgt := ⟨RB.ofInt 8, RB.zero, TM.const (RB.ofInt (-1)), TM.const (RB.ofInt (-8)),
  TM.const RB.zero⟩

/-- The node data of the end piece. -/
def endV : Array TM := memo 12 (fun i => TM.const (
    if i = 0 then -rbexp pthR + ball0 40000 else if i = 1 then -(pthR * rbexp pthR) + ball0 5000
    else if i = 3 then ball0 1500 else ball0 10000))

theorem sol_dir_end {qs rs : String} {Ap Am : Fv →ₗ[ℝ] Fv} {x : ℕ → X × X}
    (env : TauEnv qs rs Ap Am x) {t ε : ℝ} (ht : 8 ≤ t) (h0 : 0 ≤ ε) (h1 : ε ≤ 55 / 10 ^ 7)
    (h2 : t * ε ≤ 44 / 10 ^ 6) :
    ∃ p q : CardinalData, Sol (tgJ t (-1 + ε) (-t) 0) dD 0 1 p q := by
  have ht' : 36269 / 10000 ≤ t := by linarith
  have hA : |-1 + ε| ≤ 11 / 10 := by rw [abs_le]; constructor <;> linarith
  have hB : |-t| ≤ 1003 / 1000 * t := by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
  have hmem : ∀ R ∈ endDir, R ∈ allRows := fun R hR => by
    unfold allRows
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr hR)))
  set U := tgJ t (-1 + ε) (-t) 0 with hU
  obtain ⟨n0, n1⟩ := dir_node_one ht h0 h1 h2
  obtain ⟨n2, n3⟩ := dir_node_three ht h0 h1 h2
  have nf := fun s hs k hk => dir_node_far ht h0 h1 h2 (s := s) hs (k := k) hk
  refine sol_single env (z := 0) (by norm_num) (P := ⟨endT, memo 6 (fun j => TM.const (mic (dirD j))),
    endV, RB.ofFrac 1 100, 8, -1, -8, 0, 1 / 100, dD, fun i => U (i % 2) (tauNode (i / 2))⟩)
    (org1 := 0) (org2 := 1) (secT := false) ⟨hmem _ ?_, hmem _ ?_, ?_, fun j hj => ?_,
      fun i hi => ?_, ?_⟩ (by norm_num) le_rfl (dir_trueTgt ht h0 h1 h2)
    (fun _ hs => tgJ_far ht' hA hB hs) (farBound_tgJ ht' hA hB) (fun _ _ => rfl)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · refine ⟨⟨8, 0, ?_, RB.mem_zero, by norm_num⟩, ?_, ?_, TM.mem_const RB.mem_zero⟩
    · exact_mod_cast RB.mem_ofInt 8
    · exact_mod_cast TM.mem_const (RB.mem_ofInt (-1))
    · exact_mod_cast TM.mem_const (RB.mem_ofInt (-8))
  · rw [aget_memo _ hj]; exact TM.mem_const (mem_mic _)
  · unfold endV
    rw [aget_memo _ hi]
    refine TM.mem_const ?_
    have far : ∀ i, 4 ≤ i → i < 12 → (ball0 10000).Mem (U (i % 2) (tauNode (i / 2))) := by
      intro i h4 h12
      refine mem_ball0 (by norm_num) ((nf _ ?_ _ (Nat.mod_lt _ (by norm_num))).trans (by norm_num))
      interval_cases i <;> norm_num [tauNode]
    by_cases h4 : 4 ≤ i
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact far i h4 hi
    · interval_cases i
      · have := RB.mem_add (RB.mem_neg mem_ea) (mem_ball0 (q := 40000) (by norm_num)
          (n0.trans (by norm_num)))
        rw [if_pos rfl]
        convert this using 1
        simp [tauNode, hU]
      · have := RB.mem_add (RB.mem_neg (RB.mem_mul mem_pthT mem_ea)) (mem_ball0 (q := 5000)
          (by norm_num) (n1.trans (by norm_num)))
        rw [if_neg (by norm_num), if_pos rfl]
        convert this using 1
        simp [tauNode, hU]
      · rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
        refine mem_ball0 (by norm_num) ?_
        simpa [tauNode] using n2
      · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]
        refine mem_ball0 (by norm_num) ?_
        simpa [tauNode] using n3
  · have := RB.mem_ofFrac 1 (q := 100) (by norm_num)
    rw [Int.cast_one, Nat.cast_ofNat] at this
    exact this

end LJCheck
