import LJ.Num.TauEndDir

/-! The unbounded piece `t ≥ 10` of the dual profiles (one-parameter family of profiles). -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (h Node X CardinalData positiveData residues)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

lemma tgJ_val' (t A B C x : ℝ) : tgJ t A B C 0 (1 + x) =
    Real.exp (π * h) * (Real.exp ((π * h - t) * x) * (A + x * B + x * x * C)) := by
  rw [tgJ_zero, ← mul_assoc, ← Real.exp_add]
  congr 1
  · congr 1; ring
  · ring

lemma tgJ_one_at_one (t A B C : ℝ) : tgJ t A B C 1 1 =
    Real.exp (π * h) * ((π * h - t) * A + B) := by
  simp [tgJ, eJ]; ring

/-- The comparison target: the combination of the targets at `1/t = 0` and `1/t = 1/10`. -/
noncomputable def endRT (w u : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (1 - 10 * w) * tgJ 10 (0 * u) (0 + -1 * u) (-1) k s +
    10 * w * tgJ 10 (1 / 10 * u) (1 / 10 + 0 * u) 0 k s

section dual

variable {t w δ : ℝ} (ht : 10 ≤ t) (hw : w * t = 1) (h0 : 0 ≤ δ) (h1 : δ ≤ 22 / 10000)

include ht hw in
lemma w_bounds : 0 < w ∧ w ≤ 1 / 10 := by
  have h2 : 0 < w := by
    by_contra h
    have : w * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by linarith)
    linarith
  exact ⟨h2, by nlinarith⟩

include ht hw h0 in
lemma dual_core {x : ℝ} (hx : -1 ≤ x) :
    endRT w (1 + δ) 0 (1 + x) ≤ tgJ t (w * (1 + δ)) w 0 0 (1 + x) := by
  obtain ⟨w0, w1⟩ := w_bounds ht hw
  have e : endRT w (1 + δ) 0 (1 + x) = Real.exp (π * h) * (Real.exp ((π * h - 10) * x) *
      ((1 + δ + x) * (w + (10 * w - 1) * x))) := by
    unfold endRT; rw [tgJ_val', tgJ_val']; ring
  rw [e, tgJ_val']
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have e2 : Real.exp ((π * h - t) * x) = Real.exp ((π * h - 10) * x) * Real.exp (-(t - 10) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h2 := Real.add_one_le_exp (-(t - 10) * x)
  have h3 : w + (10 * w - 1) * x ≤ w * Real.exp (-(t - 10) * x) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 w0.le)
    linear_combination x * hw
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 + δ + x)
  linarith

include ht hw h0 h1

lemma dual_near_zero (h2 : Real.exp t * δ ≤ 61 / 10 * t) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1 / 32) :
    1000 * s ≤ tgJ t (w * (1 + δ)) w 0 0 s - tgJ t (w * (1 + δ)) w 0 0 0 := by
  obtain ⟨ha1, ha2⟩ := pi_h_bounds
  obtain ⟨w0, w1⟩ := w_bounds ht hw
  rw [tgJ_zero, tgJ_zero]
  set a := π * h
  have e1 : Real.exp (a * s - t * (s - 1)) = Real.exp t * Real.exp (-((t - a) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (a * 0 - t * (0 - 1)) = Real.exp t := by congr 1; ring
  rw [e1, e2]
  have hP := Real.exp_pos t
  have h3 := Real.add_one_le_exp (-((t - a) * s))
  -- the exponential dominates
  have h4 : 1000 * t + 61 / 10 * t ^ 2 ≤ Real.exp t * Real.exp (-((t - a) * s)) := by
    have b1 : Real.exp (31 / 32 * t) ≤ Real.exp t * Real.exp (-((t - a) * s)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hs1 (by linarith : 0 ≤ t)
      nlinarith
    refine le_trans ?_ b1
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, t = 10 + r := ⟨t - 10, by ring⟩
    have hr : 0 ≤ r := by linarith
    have e3 : Real.exp (31 / 32 * (10 + r)) =
        Real.exp 1 ^ 9 * Real.exp (11 / 16) * Real.exp (31 / 32 * r) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have b2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2718 / 1000)
      (le_trans (by norm_num) Real.exp_one_gt_d9.le : (2718 / 1000 : ℝ) ≤ Real.exp 1) 9
    have b3 := Real.quadratic_le_exp_of_nonneg (x := 11 / 16) (by norm_num)
    have b4 := Real.quadratic_le_exp_of_nonneg (x := 31 / 32 * r) (by linarith)
    have b5 : (15000 : ℝ) ≤ Real.exp 1 ^ 9 * Real.exp (11 / 16) :=
      le_trans (by norm_num) (mul_le_mul b2 b3 (by norm_num) (by positivity))
    rw [e3]
    refine le_trans ?_ (mul_le_mul b5 b4 (by positivity) (by positivity))
    nlinarith [sq_nonneg r]
  have h5 : Real.exp t * Real.exp (-((t - a) * s)) * δ ≥
      Real.exp t * δ - (t - a) * s * (Real.exp t * δ) := by
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hP.le h0)
    nlinarith
  have h6 : (t - a) * s * (Real.exp t * δ) ≤ t * s * (61 / 10 * t) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hs) h2 (by positivity)
      (by positivity)
  have h7 := mul_le_mul_of_nonneg_right h4 hs
  have h8 : 1000 * t * s ≤ Real.exp t * Real.exp (-((t - a) * s)) * (δ + s) - Real.exp t * δ := by
    nlinarith
  have h9 := mul_le_mul_of_nonneg_left h8 w0.le
  have e4 : w * (1000 * t * s) = 1000 * s := by linear_combination 1000 * s * hw
  rw [e4] at h9
  refine h9.trans (le_of_eq ?_)
  ring

lemma dual_trueTgt (h2 : Real.exp t * δ ≤ 61 / 10 * t) :
    TrueTgt 2 false (endRT w (1 + δ)) 0 (tgJ t (w * (1 + δ)) w 0) := by
  obtain ⟨ha1, ha2⟩ := pi_h_bounds
  obtain ⟨w0, w1⟩ := w_bounds ht hw
  have main : ∀ s : ℝ, 0 ≤ s → endRT w (1 + δ) 0 s ≤ tgJ t (w * (1 + δ)) w 0 0 s := fun s hs => by
    have := dual_core ht hw h0 (x := s - 1) (by linarith)
    rwa [add_sub_cancel] at this
  refine ⟨isJet_tgJ _ _ _ _, fun s hs _ => main s hs, fun s hs => ?_, fun s hs => ?_,
    fun h => absurd h (by norm_num), fun _ s hs hs1 => dual_near_zero ht hw h0 h1 h2 hs hs1⟩
  · have h3 := main s (by linarith [(abs_le.mp hs).1])
    have e0 : tgJ t (w * (1 + δ)) w 0 0 1 = endRT w (1 + δ) 0 1 := by
      unfold endRT; simp only [tgJ_zero]; simp; ring
    have e1 : tgJ t (w * (1 + δ)) w 0 1 1 = endRT w (1 + δ) 1 1 := by
      unfold endRT; simp only [tgJ_one_at_one]
      linear_combination -(Real.exp (π * h) * (1 + δ)) * hw
    rw [e0, e1, sub_self, sub_self]
    linarith
  · rw [if_neg (by simp), neg_zero, tgJ_two]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have e : (π * h - t) ^ 2 * (w * (1 + δ) + (s - 1) * w) + 2 * (π * h - t) * w =
        w * (t - π * h) * ((t - π * h) * (δ + s) - 2) := by ring
    rw [e]
    refine mul_nonneg (mul_nonneg w0.le (by linarith)) ?_
    nlinarith

lemma dual_node_far {s : ℝ} (hs : 3 ≤ s) {k : ℕ} (hk : k < 2) :
    |tgJ t (w * (1 + δ)) w 0 k s| ≤ 1 / 1000000 := by
  obtain ⟨ha1, ha2⟩ := pi_h_bounds
  obtain ⟨w0, w1⟩ := w_bounds ht hw
  have key : ∀ q : ℝ, |q| ≤ 32 / 10 + 32 / 30 * (s - 3) →
      |Real.exp (π * h * s - t * (s - 1)) * q| ≤ 1 / 1000000 := by
    intro q hq
    set a := π * h
    have h3 := Real.add_one_le_exp ((s - 3) / 3)
    have h4 : Real.exp (a * s - t * (s - 1)) * Real.exp ((s - 3) / 3) ≤
        Real.exp (-(1623 / 100)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith
    have h5 : Real.exp (-(1623 / 100)) ≤ 9 / 10 ^ 8 :=
      (exp_neg_split 16 (r := 23 / 100) (by norm_num) (by norm_num)).trans (by norm_num)
    have hE := Real.exp_pos (a * s - t * (s - 1))
    rw [abs_mul, abs_of_pos hE]
    calc _ ≤ Real.exp (a * s - t * (s - 1)) * (32 / 10 * Real.exp ((s - 3) / 3)) :=
          mul_le_mul_of_nonneg_left (hq.trans (by linarith)) hE.le
      _ = 32 / 10 * (Real.exp (a * s - t * (s - 1)) * Real.exp ((s - 3) / 3)) := by ring
      _ ≤ _ := by linarith
  have h3 : 0 ≤ w * (δ + s) := mul_nonneg w0.le (by linarith)
  have h4 : w * (δ + s) ≤ 1 / 10 * (δ + s) := mul_le_mul_of_nonneg_right w1 (by linarith)
  interval_cases k
  · rw [tgJ_zero]
    refine key _ ?_
    rw [show w * (1 + δ) + (s - 1) * w + (s - 1) * (s - 1) * 0 = w * (δ + s) by ring,
      abs_of_nonneg h3]
    linarith
  · rw [tgJ_one]
    refine key _ ?_
    have e : (π * h - t) * (w * (1 + δ) + (s - 1) * w) + w =
        -(δ + s) + (π * h) * (w * (δ + s)) + w := by linear_combination -(δ + s) * hw
    have h5 : 0 ≤ (π * h) * (w * (δ + s)) := mul_nonneg (by linarith) h3
    have h6 : (π * h) * (w * (δ + s)) ≤ 2 * (1 / 10 * (δ + s)) :=
      mul_le_mul (by linarith) h4 h3 (by norm_num)
    rw [e, abs_le]
    constructor <;> linarith

end dual

/-! ### The rows -/

def endDT (j : ℕ) : Tgt :=
  ⟨RB.ofInt 10, RB.zero, TM.smul (RB.ofFrac (j : ℤ) 10) (TM.aff (RB.ofFrac 10011 10000)
    (RB.ofFrac 11 10000)), TM.const (RB.ofFrac (j : ℤ) 10) + TM.smul (RB.ofInt ((j : ℤ) - 1))
      (TM.aff (RB.ofFrac 10011 10000) (RB.ofFrac 11 10000)), TM.const (RB.ofInt ((j : ℤ) - 1))⟩

def endDD (j : ℕ) : Array TM :=
  memo 6 (fun i => TM.const (mic (dualD0 i) + RB.ofFrac (j : ℤ) 10 * mic (dualD1 i)))

def endDV (j : ℕ) : Array TM :=
  memo 12 (fun i =>
      if i = 0 then TM.smul (rbexp pthR * RB.ofFrac (j : ℤ) 10) (TM.aff (RB.ofFrac 10011 10000)
        (RB.ofFrac 11 10000))
      else if i = 1 then TM.smul (rbexp pthR) (TM.smul (pthR * RB.ofFrac (j : ℤ) 10 - RB.ofInt 1)
        (TM.aff (RB.ofFrac 10011 10000) (RB.ofFrac 11 10000)) + TM.const (RB.ofFrac (j : ℤ) 10))
      else TM.const (ball0 1000000))

lemma endDual_eq (j : ℕ) :
    endDual j = mkRows (endDT j) (endDD j) (endDV j) 2 0 false RB.zero := rfl

/-- The node data of the vertex `y`. -/
noncomputable def endW (y u : ℝ) (U : ℕ → ℝ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then Real.exp (π * h) * y * u
  else if i = 1 then Real.exp (π * h) * ((π * h * y - 1) * u + y)
  else U (i % 2) (tauNode (i / 2))

lemma endDual_ok {j : ℕ} (hj : j < 2) {y c z u : ℝ} (hy : y = (j : ℝ) / 10) (hc : c = (j : ℝ) - 1)
    (hu : u = 10011 / 10000 + 11 / 10000 * z) {U : ℕ → ℝ → ℝ}
    (hU : ∀ s : ℝ, 3 ≤ s → ∀ k < 2, |U k s| ≤ 1 / 1000000) :
    (⟨endDT j, endDD j, endDV j, RB.zero, 10, y * u, y + c * u, c, 0,
      fun i => (dualD0 i : ℝ) / 1000000 + y * ((dualD1 i : ℝ) / 1000000), endW y u U⟩ :
      PairInst).Ok z 2 0 false := by
  have my : (RB.ofFrac (j : ℤ) 10).Mem y := by
    have := RB.mem_ofFrac (j : ℤ) (q := 10) (by norm_num)
    rw [Int.cast_natCast, Nat.cast_ofNat] at this
    rw [hy]; exact this
  have mc : (RB.ofInt ((j : ℤ) - 1)).Mem c := by
    have := RB.mem_ofInt ((j : ℤ) - 1)
    rw [hc]; exact_mod_cast this
  have mu : (TM.aff (RB.ofFrac 10011 10000) (RB.ofFrac 11 10000)).Mem z u := by
    have a1 := RB.mem_ofFrac 10011 (q := 10000) (by norm_num)
    have a2 := RB.mem_ofFrac 11 (q := 10000) (by norm_num)
    have := TM.mem_aff (z := z) a1 a2
    rw [hu]
    convert this using 1
  have hmem : ∀ R ∈ endDual j, R ∈ allRows := fun R hR => by
    unfold allRows
    simp only [List.mem_append]
    interval_cases j
    · exact Or.inl (Or.inr hR)
    · exact Or.inr hR
  refine ⟨hmem _ ?_, hmem _ ?_, ⟨⟨10, 0, ?_, RB.mem_zero, by norm_num⟩, TM.mem_smul my mu,
    TM.mem_add (TM.mem_const my) (TM.mem_smul mc mu), TM.mem_const mc⟩, fun i hi => ?_,
    fun i hi => ?_, RB.mem_zero⟩
  · rw [endDual_eq]; exact List.mem_cons_self
  · rw [endDual_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact_mod_cast RB.mem_ofInt 10
  · unfold endDD
    rw [aget_memo _ hi]
    exact TM.mem_const (RB.mem_add (mem_mic _) (RB.mem_mul my (mem_mic _)))
  · unfold endDV
    rw [aget_memo _ hi]
    change TM.Mem _ z (endW y u U i)
    unfold endW
    by_cases i0 : i = 0
    · rw [if_pos i0, if_pos i0]
      exact TM.mem_smul (RB.mem_mul mem_ea my) mu
    by_cases i1 : i = 1
    · rw [if_neg i0, if_pos i1, if_neg i0, if_pos i1]
      have m1 : (RB.ofInt 1).Mem 1 := by exact_mod_cast RB.mem_ofInt 1
      exact TM.mem_smul mem_ea (TM.mem_add (TM.mem_smul (RB.mem_sub (RB.mem_mul mem_pthT my) m1) mu)
        (TM.mem_const my))
    · rw [if_neg i0, if_neg i1, if_neg i0, if_neg i1]
      refine TM.mem_const (mem_ball0 (by norm_num) ((hU _ ?_ _ (Nat.mod_lt _ (by norm_num))).trans
        (by norm_num)))
      interval_cases i <;> first | omega | norm_num [tauNode]

/-- The free data of the scaled dual profiles. -/
noncomputable def dF (w : ℝ) (i : ℕ) : ℝ :=
  (dualD0 i : ℝ) / 1000000 + w * ((dualD1 i : ℝ) / 1000000)

theorem sol_dual_end {qs rs : String} {Ap Am : Fv →ₗ[ℝ] Fv} {x : ℕ → X × X}
    (env : TauEnv qs rs Ap Am x) {t w δ : ℝ} (ht : 10 ≤ t) (hw : w * t = 1) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 22 / 10000) (h2 : Real.exp t * δ ≤ 61 / 10 * t) :
    ∃ p q : CardinalData, Sol (tgJ t (w * (1 + δ)) w 0) (dF w) 2 0 p q := by
  obtain ⟨w0, w1⟩ := w_bounds ht hw
  have ht' : 36269 / 10000 ≤ t := by linarith
  have hA : |w * (1 + δ)| ≤ 11 / 10 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have hB : |w| ≤ 1003 / 1000 * t := by rw [abs_of_pos w0]; linarith
  set U := tgJ t (w * (1 + δ)) w 0 with hU
  have nf : ∀ s : ℝ, 3 ≤ s → ∀ k < 2, |U k s| ≤ 1 / 1000000 :=
    fun s hs k hk => dual_node_far ht hw h0 h1 hs hk
  set z := (δ - 11 / 10000) / (11 / 10000) with hz
  have hzu : 1 + δ = 10011 / 10000 + 11 / 10000 * z := by rw [hz]; ring
  have hz1 : |z| ≤ 1 := by
    rw [hz, abs_le, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
    constructor <;> linarith
  have o0 := endDual_ok (j := 0) (by norm_num) (y := 0) (c := -1) (z := z) (u := 1 + δ)
    (by norm_num) (by norm_num) hzu nf
  have o1 := endDual_ok (j := 1) (by norm_num) (y := 1 / 10) (c := 0) (z := z) (u := 1 + δ)
    (by norm_num) (by norm_num) hzu nf
  obtain ⟨p, q, H⟩ := sol_of_rows env hz1 o0 o1 le_rfl (by norm_num) (l := 1 - 10 * w) (m := 10 * w)
    (by linarith) (by linarith) (by ring) (U := U)
    (by
      have := dual_trueTgt ht hw h0 h1 h2
      simp only [mul_zero, add_zero]
      exact this)
    (fun _ hs => tgJ_far ht' hA hB hs) (farBound_tgJ ht' hA hB) (fun i hi => by
      dsimp only
      unfold endW
      by_cases i0 : i = 0
      · subst i0
        rw [if_pos rfl, if_pos rfl, hU]
        change _ = tgJ t _ w 0 0 ((1 : ℕ) : ℝ)
        rw [Nat.cast_one, tgJ_zero]; simp; ring
      by_cases i1 : i = 1
      · subst i1
        rw [if_neg i0, if_pos rfl, if_neg i0, if_pos rfl, hU]
        change _ = tgJ t _ w 0 1 ((1 : ℕ) : ℝ)
        rw [Nat.cast_one, tgJ_one_at_one]
        linear_combination (Real.exp (π * h) * (1 + δ)) * hw
      · rw [if_neg i0, if_neg i1, if_neg i0, if_neg i1]; ring)
  refine ⟨p, q, ?_⟩
  convert H using 1
  funext i
  unfold dF
  ring

end LJCheck
