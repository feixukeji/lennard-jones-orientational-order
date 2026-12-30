import LJ.Num.Cells

/-! The two origins, the tail `s ≥ 89.5` and the barrier for the sine product. -/

open Set MeasureTheory
open scoped Real Topology

namespace LJCheck

open OAI.SharpPlanar (b b_pos h h_pos Node X CardinalData Pmoment cardinalSeries cardinal K
  positiveData Q D P densityBound kernelEnvelope basisMoment residues)
open LJ (data1 data2 extras Hf Hf' T1 T1' T2 T2' sys rhs aLJ kappa VS VLhat tau0 expSum trunc)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkEnv

/-! ### Elementary bounds on the constants -/

lemma kappa_bounds : 36 / 10 ≤ kappa ∧ kappa ≤ 37 / 10 := by
  unfold LJ.kappa
  have hb1 : (866 : ℝ) / 1000 ≤ b := by
    have h1 := OAI.SharpPlanar.b_sq
    have h2 := b_pos
    nlinarith
  have hb2 : b ≤ 8661 / 10000 := by
    have h1 := OAI.SharpPlanar.b_sq
    have h2 := b_pos
    nlinarith
  have h3 := Real.pi_gt_d4
  have h4 := Real.pi_lt_d4
  have hb := b_pos
  constructor
  · rw [le_div_iff₀ hb]; nlinarith
  · rw [div_le_iff₀ hb]; nlinarith

set_option linter.unusedSectionVars false

section generic

variable [LJ.Pot] [PotB] [PotOk]

/-! ### The direct origin -/

lemma VS_lower {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) : (100000 : ℝ) ≤ VS s := by
  have hk := kappa_bounds
  have hk0 : 0 < kappa := LJ.kappa_pos
  have t : tau0 = kappa := rfl
  rw [LJ.VS_eq hs.ne']
  unfold LJ.Lpoly
  rw [t]
  set x := kappa * s with hx
  have hx0 : 0 ≤ x := (mul_pos hk0 hs).le
  have hx1 : x ≤ 463 / 1000 := by
    have := mul_le_mul hk.2 hs8 hs.le (by norm_num : (0 : ℝ) ≤ 37 / 10)
    linarith
  have e : -kappa * s = -x := by rw [hx]; ring
  rw [e]
  have he1 : 53 / 100 ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have e5 : 1 ≤ expSum 5 x := by
    unfold LJ.expSum
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have : 0 ≤ ∑ j ∈ Finset.range 5, x ^ (j + 1) / ((j + 1).factorial : ℝ) :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  have e2 : expSum 2 x ≤ Real.exp x := by
    unfold LJ.expSum
    exact Real.sum_le_exp_of_nonneg hx0 3
  have h2 : Real.exp (-x) * expSum 2 x ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h20 : 0 ≤ expSum 2 x := Finset.sum_nonneg fun j _ => by positivity
  have a6 := LJ.potB_bounds
  have a12 := LJ.potA_bounds
  have hs3 : s ^ 3 ≤ 1 / 512 := by
    refine (pow_le_pow_left₀ hs.le hs8 3).trans (by norm_num)
  have hs6 : s ^ 6 ≤ 1 / 262144 := by
    refine (pow_le_pow_left₀ hs.le hs8 6).trans (by norm_num)
  have h6 : (262144 : ℝ) ≤ (s ^ 6)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (pow_pos hs 6)]
    exact hs6.trans (by norm_num)
  have main : (1 / 2 : ℝ) ≤ Real.exp (-x) * (LJ.Pot.A * expSum 5 x -
      2 * LJ.Pot.B * s ^ 3 * expSum 2 x) := by
    have t1 : 53 / 100 ≤ Real.exp (-x) * (LJ.Pot.A * expSum 5 x) := by
      have h3 : 1 ≤ LJ.Pot.A * expSum 5 x := one_le_mul_of_one_le_of_one_le a12.1 e5
      exact he1.trans (le_mul_of_one_le_right (Real.exp_pos _).le h3)
    have t2 : Real.exp (-x) * (2 * LJ.Pot.B * s ^ 3 * expSum 2 x) ≤ 4 / 512 := by
      have e3 : Real.exp (-x) * (2 * LJ.Pot.B * s ^ 3 * expSum 2 x) =
          (2 * LJ.Pot.B) * s ^ 3 * (Real.exp (-x) * expSum 2 x) := by ring
      rw [e3]
      have h4 : 2 * LJ.Pot.B * s ^ 3 ≤ 4 * (1 / 512) :=
        mul_le_mul (by linarith [a6.2]) hs3 (by positivity) (by norm_num)
      have h5 := mul_le_mul h4 h2 (mul_nonneg (Real.exp_pos _).le h20) (by norm_num)
      linarith
    rw [mul_sub]
    linarith
  have e6 : Real.exp (-x) * (LJ.Pot.A * (s ^ 6)⁻¹ * expSum 5 x -
        2 * LJ.Pot.B * (s ^ 3)⁻¹ * expSum 2 x) =
      (s ^ 6)⁻¹ * (Real.exp (-x) * (LJ.Pot.A * expSum 5 x -
        2 * LJ.Pot.B * s ^ 3 * expSum 2 x)) := by
    have hs0 : s ≠ 0 := hs.ne'
    field_simp
  rw [e6]
  have := mul_le_mul h6 main (by norm_num) (by positivity)
  linarith

section env

variable {q : Quad} {r : Coef × Coef} (ok : EnvOk q r)

lemma abs_Hf_le {p p' : CardinalData} {s : ℝ} (hs : 0 ≤ s) :
    |Hf p p' s| ≤ (25 * |p.C| + densityBound * (|p.c₀| + |p.d₀| + ‖p.x‖)) +
      (25 * |p'.C| + densityBound * (|p'.c₀| + |p'.d₀| + ‖p'.x‖)) * (29 / 10) := by
  unfold Hf
  have h1 := abs_cardinalSeries_le p 0 s
  rw [pow_zero, mul_one] at h1
  rw [OAI.SharpPlanar.cardinal_eq_cardinalSeries]
  have h2 := OAI.SharpPlanar.K_bound p' 0 hs
  have h3 : kernelEnvelope 0 s ≤ 29 / 10 := by
    rcases kernelEnvelope_le 0 (s := s) (t := 0) hs with h | h
    · simpa using h
    · exact absurd h (lt_irrefl 0)
  have hd := OAI.SharpPlanar.densityBound_nonneg
  refine (abs_add_le _ _).trans (add_le_add h1 (h2.trans ?_))
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

include ok in
lemma direct_origin {x1 x2 : X} (hx : Close r x1 x2) {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    Hf (data1 x1) (data2 x2) s < T1 s := by
  have hV := VS_lower hs hs8
  have hT : VS s ≤ T1 s := by
    unfold T1
    exact le_mul_of_one_le_left (by linarith)
      (Real.one_le_exp (mul_nonneg (mul_nonneg Real.pi_pos.le h_pos.le) hs.le))
  have hH := abs_Hf_le (p := data1 x1) (p' := data2 x2) hs.le
  have n1 := (normOk1 ok).2
  have n2 := (normOk2 ok).2
  have v1 := Vbound (p := data1 x1) (co := r.1) hx.1
  have v2 := Vbound (p := data2 x2) (co := r.2) hx.2
  have b1 : Vval (data1 x1) r.1 ≤ 6000 := by
    unfold Vval
    have e1 : |(data1 x1).C| = 1 / 2 := by
      have : (data1 x1).C = -1 / 2 := rfl
      rw [this, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; norm_num
    have e2 : |(data1 x1).c₀| + |(data1 x1).d₀| ≤ 10 := extras1 x1
    rw [e1]; linarith
  have b2 : Vval (data2 x2) r.2 ≤ 6000 := by
    unfold Vval
    have e1 : |(data2 x2).C| = 1 / 2 := by
      have : (data2 x2).C = 1 / 2 := rfl
      rw [this, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have e2 : |(data2 x2).c₀| + |(data2 x2).d₀| ≤ 10 := extras2 x2
    rw [e1]; linarith
  have h1 := (v1.trans b1)
  have h2 := mul_le_mul_of_nonneg_right (v2.trans b2) (by norm_num : (0 : ℝ) ≤ 29 / 10)
  have h3 := le_abs_self (Hf (data1 x1) (data2 x2) s)
  linarith

end env

/-! ### The dual origin -/

lemma continuousOn_VLhat : ContinuousOn VLhat (Ici 0) := by
  intro y0 _
  unfold LJ.VLhat
  set f : ℝ → ℝ := fun τ => kappa * (LJ.Pot.A * τ ^ 4 / 120 - LJ.Pot.B * τ) with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun τ => |f τ|)
    (Filter.Eventually.of_forall fun y => ?_) ?_ (hfc.abs.intervalIntegrable _ _) ?_
  · exact (hfc.measurable.mul (by fun_prop : Measurable fun τ : ℝ =>
      Real.exp (-(kappa ^ 2 * y) / τ))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine Filter.Eventually.of_forall fun τ hτ => ?_
    rw [uIoc_of_le LJ.tau0_pos.le] at hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (sq_nonneg _) hy) hτ.1.le)
  · exact Filter.Eventually.of_forall fun τ _ =>
      (by fun_prop : Continuous fun y : ℝ => f τ * Real.exp (-(kappa ^ 2 * y) / τ)).continuousWithinAt

end generic

/-- `F₂(0) = 0` (the Fourier transform of the auxiliary function vanishes at the origin). -/
lemma F2_zero {x1 x2 : X} (hsys : sys (x1, x2) = rhs) :
    Hf (data2 x2) (data1 x1) 0 - T2 0 = 0 := by
  classical
  have hF := fun n : Node => Fs_node hsys 0 n
  have hG := fun n : Node => Fs_node hsys 1 n
  have I1 : ∀ n : Node, Hf (data1 x1) (data2 x2) n.val = T1 n.val ∧
      Hf' (data1 x1) (data2 x2) n.val = T1' n.val := by
    intro n
    have hn : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.property.1
    have h := hF n
    unfold Fs at h
    rw [if_pos rfl, if_pos rfl, T1J_zero hn.ne', T1J_one hn, HJ_zero, HJ_one] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have I2 : ∀ n : Node, Hf (data2 x2) (data1 x1) n.val = T2 n.val ∧
      Hf' (data2 x2) (data1 x1) n.val = T2' n.val := by
    intro n
    have hn : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.property.1
    have h := hG n
    unfold Fs at h
    rw [if_neg one_ne_zero, if_neg one_ne_zero, G2J_zero hn, G2J_one hn, HJ_zero, HJ_one] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  set W := LJ.W with hW
  set Pr := LJ.mkPair 1 (data1 x1) (data2 x2) with hP
  have hfW : ∀ s, LJ.W s - Pr.f s =
      Real.exp (-(π * h) * s) * (T1 s - Hf (data1 x1) (data2 x2) s) := by
    intro s
    have he : Real.exp (-(π * h) * s) * Real.exp (π * h * s) = 1 := by
      rw [← Real.exp_add, show -(π * h) * s + π * h * s = 0 by ring, Real.exp_zero]
    change LJ.W s - (1 * LJ.VL s + Real.exp (-(π * h) * s) * Hf (data1 x1) (data2 x2) s) = _
    rw [mul_sub]
    unfold LJ.T1 LJ.VS
    rw [← mul_assoc, he]
    ring
  have hg : ∀ y, Pr.g y = Real.exp (-(π * h) * y) * (Hf (data2 x2) (data1 x1) y - T2 y) := by
    intro y
    have he : Real.exp (-(π * h) * y) * Real.exp (π * h * y) = 1 := by
      rw [← Real.exp_add, show -(π * h) * y + π * h * y = 0 by ring, Real.exp_zero]
    change 1 * VLhat y + Real.exp (-(π * h) * y) * Hf (data2 x2) (data1 x1) y = _
    rw [mul_sub]
    unfold LJ.T2
    rw [mul_neg, ← mul_assoc, he]
    ring
  have cf : ∀ n : Node, Pr.f n.val = LJ.W n.val ∧ Pr.f' n.val = LJ.W' n.val := by
    intro n
    have h1 := I1 n
    have he : Real.exp (-(π * h) * (n.val : ℝ)) * Real.exp (π * h * (n.val : ℝ)) = 1 := by
      rw [← Real.exp_add, show -(π * h) * (n.val : ℝ) + π * h * n.val = 0 by ring, Real.exp_zero]
    constructor
    · have := hfW n.val
      rw [h1.1, sub_self, mul_zero] at this
      linarith
    · change 1 * LJ.VL' n.val + (Real.exp (-(π * h) * n.val) * (-(π * h)) *
        Hf (data1 x1) (data2 x2) n.val
        + Real.exp (-(π * h) * n.val) * Hf' (data1 x1) (data2 x2) n.val) = LJ.W' n.val
      rw [h1.1, h1.2]
      unfold LJ.T1 LJ.T1' LJ.VS
      linear_combination (LJ.W' (n.val : ℝ) - LJ.VL' (n.val : ℝ)) * he
  have cg : ∀ n : Node, Pr.g n.val = 0 ∧ Pr.g' n.val = 0 := by
    intro n
    have h2 := I2 n
    have he : Real.exp (-(π * h) * (n.val : ℝ)) * Real.exp (π * h * (n.val : ℝ)) = 1 := by
      rw [← Real.exp_add, show -(π * h) * (n.val : ℝ) + π * h * n.val = 0 by ring, Real.exp_zero]
    constructor
    · rw [hg, h2.1, sub_self, mul_zero]
    · change 1 * LJ.VLhat' n.val + (Real.exp (-(π * h) * n.val) * (-(π * h)) *
        Hf (data2 x2) (data1 x1) n.val + Real.exp (-(π * h) * n.val) *
        Hf' (data2 x2) (data1 x1) n.val) = 0
      rw [h2.1, h2.2]
      unfold LJ.T2 LJ.T2'
      linear_combination (-(LJ.VLhat' (n.val : ℝ))) * he
  have hnode : ∀ p : ℤ × ℤ, p ≠ 0 → ∃ n : Node, (OAI.SharpPlanar.hexNat p : ℝ) = (n.val : ℝ) :=
    fun p hp => ⟨OAI.SharpPlanar.hexNode p hp, rfl⟩
  have hsplit : ∀ (F : ℤ × ℤ → ℝ), Summable F → ∑' p, F p = F 0 + ∑' p : LJ.NZ, F p.1 := by
    intro F hF
    have := hF.sum_add_tsum_subtype_compl {(0 : ℤ × ℤ)}
    rw [Finset.sum_singleton] at this
    rw [← this]
    congr 1
    exact (Equiv.subtypeEquivRight (fun p => by simp)).tsum_eq (fun p : LJ.NZ => F p.1)
  have h00 : OAI.SharpPlanar.hexNat (0 : ℤ × ℤ) = 0 := by decide
  have hval := Pr.poisson_value
  have hder := Pr.poisson_deriv
  rw [hsplit _ Pr.summable_f_hex, hsplit _ Pr.summable_g_hex] at hval
  rw [hsplit _ Pr.summable_mf', hsplit _ Pr.summable_g_hex, hsplit _ Pr.summable_mg'] at hder
  simp only [h00, Nat.cast_zero, zero_mul, zero_add] at hval hder
  have s1 : ∑' p : LJ.NZ, Pr.f (OAI.SharpPlanar.hexNat p.1) = 2 * LJ.eTri := by
    rw [LJ.eTri_eq]
    have : ∀ p : LJ.NZ, Pr.f (OAI.SharpPlanar.hexNat p.1) = LJ.W (OAI.SharpPlanar.hexNat p.1) := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      rw [hn]; exact (cf n).1
    rw [tsum_congr this]; ring
  have s2 : ∑' p : LJ.NZ, Pr.g (OAI.SharpPlanar.hexNat p.1) = 0 := by
    have : ∀ p : LJ.NZ, Pr.g (OAI.SharpPlanar.hexNat p.1) = 0 := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      rw [hn]; exact (cg n).1
    rw [tsum_congr this, tsum_zero]
  have s3 : ∑' p : LJ.NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) *
      Pr.f' (OAI.SharpPlanar.hexNat p.1) = 0 := by
    have : ∀ p : LJ.NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) * Pr.f' (OAI.SharpPlanar.hexNat p.1) =
        (OAI.SharpPlanar.hexNat p.1 : ℝ) * LJ.W' (OAI.SharpPlanar.hexNat p.1) := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      rw [hn, (cf n).2]
    rw [tsum_congr this, LJ.tsum_hexNat_W']
  have s4 : ∑' p : LJ.NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) *
      Pr.g' (OAI.SharpPlanar.hexNat p.1) = 0 := by
    have : ∀ p : LJ.NZ, (OAI.SharpPlanar.hexNat p.1 : ℝ) *
        Pr.g' (OAI.SharpPlanar.hexNat p.1) = 0 := by
      intro p
      obtain ⟨n, hn⟩ := hnode p.1 p.2
      rw [hn, (cg n).2, mul_zero]
    rw [tsum_congr this, tsum_zero]
  rw [s1, s2] at hval
  rw [s2, s3, s4] at hder
  have g0 : Pr.g 0 = 0 := by linarith
  have h0 := hg 0
  rw [g0, mul_zero, Real.exp_zero, one_mul] at h0
  exact h0.symm

variable [LJ.Pot] [PotB] [PotOk]

lemma hasDerivAt_HJ (p q : CardinalData) (k : ℕ) (s : ℝ) :
    HasDerivAt (HJ p q k) ((k + 1) * HJ p q (k + 1) s) s := by
  have h := ((OAI.SharpPlanar.cardinalSeries_hasDerivAt p k s).add
    (OAI.SharpPlanar.K_hasDerivAt q k s)).div_const (k.factorial : ℝ)
  have e : HJ p q k = fun s => (cardinalSeries p k s + K q k s) / (k.factorial : ℝ) := by
    funext x; unfold HJ Hex; rw [one_pow, mul_one]
  rw [e]
  refine h.congr_deriv ?_
  unfold HJ Hex
  rw [one_pow, mul_one, Nat.factorial_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

section env

variable {q : Quad} {r : Coef × Coef} (ok : EnvOk q r)

set_option maxHeartbeats 1000000 in
include ok in
lemma dual_origin (hc : originCheckCore (mkEnv q r) = true) {x1 x2 : X} (hx : Close r x1 x2)
    (hF0 : Hf (data2 x2) (data1 x1) 0 - T2 0 = 0) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1 / 256) :
    T2 y < Hf (data2 x2) (data1 x1) y := by
  unfold originCheckCore at hc
  set z1 := (mkEnv q r).X.kappa * RB.ofFrac 1 256 with hz1
  set z : ℝ := LJ.kappa * (1 / 256) with hz
  have hk0 : 0 < LJ.kappa := LJ.kappa_pos
  have hz0 : 0 < z := by positivity
  have hkm : (mkEnv q r).X.kappa.Mem LJ.kappa := by rw [mkEnv_X]; exact mem_kappa
  have hzm : z1.Mem z := by
    have h1 := RB.mem_ofFrac 1 (q := 256) (by norm_num)
    exact RB.mem_mul hkm (by simpa using h1)
  rw [Option.any_eq_true] at hc
  obtain ⟨g1, hg1, hc⟩ := hc
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hc
  obtain ⟨hL, hmain⟩ := hc
  have hg := mem_g1At hzm hg1
  have a6m : (mkEnv q r).X.a6.Mem (LJ.Pot.B) := by rw [mkEnv_X]; exact mem_a6 ok.ctx
  have cv6m : (cv6 (mkEnv q r).X).Mem cv6R := by rw [mkEnv_X]; exact mem_cv6 ok.ctx
  have hE : ∀ p : ℕ, 1 ≤ p → (rbexp (-z1) * gUp z1 g1 p).Mem (Ei p z) := by
    intro p hp
    rw [Ei_eq_Gs]
    exact RB.mem_mul (mem_rbexp (RB.mem_neg hzm)) (mem_gUp hzm hz0 hg p hp)
  have E2m := hE 2 (by norm_num)
  have E6m := hE 6 (by norm_num)
  have kk := RB.mem_mul hkm hkm
  have a6kk := RB.mem_mul a6m kk
  have dv : ∀ {a : RB} {x : ℝ} (n : ℕ), 0 < n → a.Mem x → (a.divNat n).Mem (x / n) :=
    fun n hn h => RB.mem_divNat hn h
  have Vdm := RB.mem_mul kk (RB.mem_sub (RB.mem_mul a6kk E2m) (dv 4 (by norm_num) cv6m))
  have Vvm := RB.mem_mul hkm (RB.mem_sub (RB.mem_mul cv6m E6m) (dv 2 (by norm_num) a6kk))
  have Lm' := RB.mem_add Vdm (RB.mem_mul mem_pthR Vvm)
  set a6v : ℝ := LJ.Pot.B with ha6v
  set Vd : ℝ := LJ.kappa * LJ.kappa * (a6v * (LJ.kappa * LJ.kappa) * Ei 2 z - cv6R / (4 : ℕ)) with hVd
  set Vv : ℝ := LJ.kappa * (cv6R * Ei 6 z - a6v * (LJ.kappa * LJ.kappa) / (2 : ℕ)) with hVv
  set L : ℝ := Vd + pth * Vv with hLv
  have Lm : (originL (mkEnv q r) g1).Mem L := Lm'
  have hL0 : 0 < L := by
    have h1 := RB.lo_le Lm
    have h2 : (0 : ℝ) < (((originL (mkEnv q r) g1).lo : ℤ) : ℝ) := Int.cast_pos.mpr hL
    exact pos_of_mul_pos_left (h2.trans_le h1) (by positivity)
  -- the jet of `H`
  set c : ℝ := 1 / 512 with hcd
  set p₁ := data2 (xref r.2) with hp1
  set p₂ := data1 (xref r.1) with hp2
  have hcast : ((16 : ℕ) : ℝ) / 8192 = c := by rw [hcd]; norm_num
  have hKT : KT = 20 := rfl
  have ha : ∀ k < 20, (aget (hJet (mkEnv q r).X (mkEnv q r).mu2 16 16 KT) k).Mem
      (HJ p₁ p₂ k c * c ^ k) := by
    intro k hk
    have h := mem_hJet2 ok (cn := 16) (rn := 16) (K := KT) (k := k) (by norm_num) (by norm_num)
      (by omega) (Or.inr (by norm_num))
    rw [hcast] at h
    exact h
  have herr : ∀ k < 20, |HJ (data2 x2) (data1 x1) k c * c ^ k - HJ p₁ p₂ k c * c ^ k| * 2 ^ 80 ≤
      ((aget (hErr 16 16 KT) k : ℤ) : ℝ) := by
    intro k hk
    have h := Fs_err ok (side := 1) (cn := 16) (rn := 16) (K := KT) (k := k) (by omega)
      (by omega) hx.1 hx.2
    rw [hcast] at h
    unfold Fs at h
    rw [if_neg one_ne_zero, if_neg one_ne_zero] at h
    have e : (HJ (data2 x2) (data1 x1) k c + G2J k c) * c ^ k -
        (HJ (data2 (xref r.2)) (data1 (xref r.1)) k c + G2J k c) * c ^ k =
        HJ (data2 x2) (data1 x1) k c * c ^ k - HJ p₁ p₂ k c * c ^ k := by rw [hp1, hp2]; ring
    rwa [e] at h
  have hrem : ∀ s ∈ Icc (0 : ℝ) (1 / 256), |HJ (data2 x2) (data1 x1) 20 s| * c ^ 20 * 2 ^ 80 ≤
      (hRem (mkEnv q r).V2 (mkEnv q r).V1 16 16 KT : ℝ) := by
    intro s hs
    rw [mkEnv_V1, mkEnv_V2]
    have m1 : (bigV (list2 r.2)).Mem (Vval (data2 x2) (list2 r.2).co) := by
      have h := mem_bigV (rep2 r.2)
      exact h
    have m2 : (bigV (list1 r.1)).Mem (Vval (data1 x1) (list1 r.1).co) := by
      have h := mem_bigV (rep1 r.1)
      exact h
    have h := hRem_bound m1 m2 hx.2 hx.1 (cn := 16) (rn := 16) (K' := 20) (by norm_num)
      le_rfl (s := s) (by simpa using hs.1)
    have hc00 : (0 : ℝ) ≤ c := by rw [hcd]; norm_num
    rw [hcast, Hex_eq_HJ, abs_mul, abs_of_nonneg (pow_nonneg hc00 20)] at h
    exact h
  -- `F₂' > 0`
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) (1 / 256), 0 < Fs 1 x1 x2 1 t := by
    intro t ht
    have hc0 : 0 < c := by rw [hcd]; norm_num
    set σ := (t - c) / c with hσd
    have htσ : t = c + c * σ := by rw [hσd, mul_div_cancel₀ _ hc0.ne']; ring
    have h2c : 2 * c = 1 / 256 := by rw [hcd]; norm_num
    clear_value c
    have hσ : |σ| ≤ 1 := by
      rw [hσd, abs_div, abs_of_pos hc0, div_le_one hc0, abs_le]
      have h1 := ht.1
      have h2 := ht.2
      exact ⟨by linarith only [h1, hc0], by linarith only [h2, h2c]⟩
    set G : ℕ → ℝ → ℝ := fun k x => (k + 1) * HJ (data2 x2) (data1 x1) (k + 1) (x - 1) with hG
    have hGj : IsJet G := by
      intro k x _
      have h1 := hasDerivAt_HJ (data2 x2) (data1 x1) (k + 1) (x - 1)
      have h2 := (h1.comp x ((hasDerivAt_id x).sub_const 1)).const_mul ((k : ℝ) + 1)
      refine h2.congr_deriv ?_
      rw [hG]; dsimp only; push_cast; ring
    set R : ℝ := (hRem (mkEnv q r).V2 (mkEnv q r).V1 16 16 KT : ℝ) / 2 ^ 80 with hR
    have hB : ∀ x ∈ Icc (c + 1 - c) (c + 1 + c), |G 19 x| * c ^ 19 ≤ 20 * R / c := by
      intro x hx'
      have hs : x - 1 ∈ Icc (0 : ℝ) (1 / 256) :=
        ⟨by linarith only [hx'.1], by linarith only [hx'.2, h2c]⟩
      have h := hrem _ hs
      rw [← le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 80), ← hR] at h
      rw [hG]; dsimp only
      rw [le_div_iff₀ hc0, abs_mul]
      have e : |((19 : ℕ) : ℝ) + 1| = 20 := by norm_num
      rw [e]
      have e2 : 20 * |HJ (data2 x2) (data1 x1) (19 + 1) (x - 1)| * c ^ 19 * c =
          20 * (|HJ (data2 x2) (data1 x1) 20 (x - 1)| * c ^ 20) := by
        rw [pow_succ c 19]; ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    have hT := taylor_bound hGj hc0 (by linarith : c < c + 1) 19 hB hσ
    have hB0 : 0 ≤ 20 * R / c := (mul_nonneg (abs_nonneg _) (pow_nonneg hc0.le _)).trans
      (hB (c + 1) ⟨by linarith, by linarith⟩)
    have hT' := (abs_le.mp (hT.trans (mul_le_of_le_one_right hB0
      (pow_le_one₀ (abs_nonneg _) hσ)))).1
    rw [Finset.sum_range_succ'] at hT'
    simp only [pow_zero, mul_one] at hT'
    have eG : G 0 (c + 1 + c * σ) = HJ (data2 x2) (data1 x1) 1 t := by
      rw [hG]; dsimp only
      rw [show c + 1 + c * σ - 1 = t by rw [htσ]; ring]; simp
    have eG0 : G 0 (c + 1) = HJ (data2 x2) (data1 x1) 1 c := by
      rw [hG]; dsimp only
      rw [show c + 1 - 1 = c by ring]; simp
    rw [eG, eG0] at hT'
    have htail : -(∑ k ∈ Finset.range 18, |G (k + 1) (c + 1) * c ^ (k + 1)|) ≤
        ∑ k ∈ Finset.range 18, G (k + 1) (c + 1) * c ^ (k + 1) * σ ^ (k + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      refine neg_le_of_abs_le ?_
      rw [abs_mul (G (k + 1) (c + 1) * c ^ (k + 1)), abs_pow σ]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hσ)
    have hcoeff : ∀ k < 20, |HJ (data2 x2) (data1 x1) k c * c ^ k| * 2 ^ 80 ≤
        (((aget (hJet (mkEnv q r).X (mkEnv q r).mu2 16 16 KT) k).absHi +
          aget (hErr 16 16 KT) k : ℤ) : ℝ) := by
      intro k hk
      have h1 := RB.abs_le_absHi (ha k hk)
      have h2 := herr k hk
      have h3 : |HJ (data2 x2) (data1 x1) k c * c ^ k| ≤ |HJ p₁ p₂ k c * c ^ k| +
          |HJ (data2 x2) (data1 x1) k c * c ^ k - HJ p₁ p₂ k c * c ^ k| := by
        have := abs_add_le (HJ p₁ p₂ k c * c ^ k)
          (HJ (data2 x2) (data1 x1) k c * c ^ k - HJ p₁ p₂ k c * c ^ k)
        rwa [add_sub_cancel] at this
      have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 ^ 80 by positivity)
      rw [add_mul] at h4
      rw [Int.cast_add]
      linarith
    have hsum : (∑ k ∈ Finset.range 18, |G (k + 1) (c + 1) * c ^ (k + 1)|) * c * 2 ^ 80 ≤
        ((sumInt (fun i => ((i + 2 : ℕ) : ℤ) *
          ((aget (hJet (mkEnv q r).X (mkEnv q r).mu2 16 16 KT) (i + 2)).absHi +
            aget (hErr 16 16 KT) (i + 2))) (KT - 2) : ℤ) : ℝ) := by
      have e18 : KT - 2 = 18 := rfl
      rw [e18, sumInt_eq, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have h3 := hcoeff (k + 2) (by omega)
      have e : |G (k + 1) (c + 1) * c ^ (k + 1)| * c * 2 ^ 80 =
          (((k + 2 : ℕ)) : ℝ) * (|HJ (data2 x2) (data1 x1) (k + 2) c * c ^ (k + 2)| * 2 ^ 80) := by
        rw [hG]; dsimp only
        rw [show c + 1 - 1 = c by ring, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (pow_nonneg hc0.le (k + 1)), abs_of_nonneg (pow_nonneg hc0.le (k + 2)),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1),
          pow_succ c (k + 1)]
        push_cast; ring
      rw [e, Int.cast_mul, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    have h1c := herr 1 (by norm_num)
    have h1m := RB.lo_le (ha 1 (by norm_num))
    rw [pow_one] at h1c h1m
    have h1v : ((((aget (hJet (mkEnv q r).X (mkEnv q r).mu2 16 16 KT) 1).lo -
        aget (hErr 16 16 KT) 1 : ℤ)) : ℝ) ≤ HJ (data2 x2) (data1 x1) 1 c * c * 2 ^ 80 := by
      have h2 := (abs_le.mp (show |(HJ (data2 x2) (data1 x1) 1 c * c - HJ p₁ p₂ 1 c * c) * 2 ^ 80| ≤
          ((aget (hErr 16 16 KT) 1 : ℤ) : ℝ) by
        rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 80)])).1
      rw [sub_mul] at h2
      rw [Int.cast_sub]
      linarith
    -- the dual target
    have htpos : 0 < t := ht.1
    have htz : LJ.kappa * t ≤ z := mul_le_mul_of_nonneg_left ht.2.le hk0.le
    have hkt : 0 < LJ.kappa * t := mul_pos hk0 htpos
    have hV : L ≤ G2J 1 t := by
      have e : G2J 1 t = Real.exp (pth * t) * (VJ 1 t + pth * VJ 0 t) := by
        unfold G2J EPJ
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp
        ring
      have e0 : VJ 0 t = LJ.kappa * (cv6R * Ei 6 (LJ.kappa * t) + cv3R * Ei 3 (LJ.kappa * t)) := by
        unfold VJ EiJet; simp
      have e1 : VJ 1 t = LJ.kappa * LJ.kappa *
          (a6v * (LJ.kappa * LJ.kappa) * Ei 2 (LJ.kappa * t) - cv6R * Ei 5 (LJ.kappa * t)) := by
        unfold VJ EiJet cv3R
        rw [show (6 : ℤ) - ((1 : ℕ) : ℤ) = 5 by norm_num,
          show (3 : ℤ) - ((1 : ℕ) : ℤ) = 2 by norm_num, ← ha6v]
        simp
        ring
      have a6pos : 0 ≤ a6v := by rw [ha6v]; exact LJ.Pot.B_nonneg
      have cv6pos : 0 < cv6R := by
        unfold cv6R
        have := LJ.Pot.A_pos
        positivity
      have E2 := Ei_antitone 2 hkt htz
      have E6 := Ei_antitone 6 hkt htz
      have E5 : Ei 5 (LJ.kappa * t) ≤ 1 / 4 := by
        have h := Ei_le_inv 5 (by norm_num) hkt
        norm_num at h ⊢; exact h
      have E3 : Ei 3 (LJ.kappa * t) ≤ 1 / 2 := by
        have h := Ei_le_inv 3 (by norm_num) hkt
        norm_num at h ⊢; exact h
      have b1 : Vd ≤ VJ 1 t := by
        rw [e1, hVd]
        refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) (mul_self_nonneg _)
        · exact mul_le_mul_of_nonneg_left E2 (mul_nonneg a6pos (mul_self_nonneg _))
        · have := mul_le_mul_of_nonneg_left E5 cv6pos.le
          push_cast; linarith
      have b0 : Vv ≤ VJ 0 t := by
        rw [e0, hVv]
        refine mul_le_mul_of_nonneg_left ?_ hk0.le
        have h6 := mul_le_mul_of_nonneg_left E6 cv6pos.le
        have h3 := mul_le_mul_of_nonneg_left E3
          (mul_nonneg a6pos (mul_self_nonneg LJ.kappa))
        unfold cv3R
        rw [← ha6v]
        push_cast
        linarith
      have hp0 : 0 ≤ pth := mul_nonneg Real.pi_pos.le h_pos.le
      have hsum' : L ≤ VJ 1 t + pth * VJ 0 t := by
        rw [hLv]; exact add_le_add b1 (mul_le_mul_of_nonneg_left b0 hp0)
      rw [e]
      exact hsum'.trans (le_mul_of_one_le_left (hL0.le.trans hsum')
        (Real.one_le_exp (mul_nonneg hp0 htpos.le)))
    -- combine
    have hρm : (RB.ofFrac 1 512).Mem c := by
      have h := RB.mem_ofFrac 1 (q := 512) (by norm_num)
      rw [hcd]; simpa using h
    have hρL := RB.lo_le (RB.mem_mul hρm Lm)
    have hmain' : (0 : ℝ) < ((originH (mkEnv q r) : ℤ) : ℝ) +
        (((RB.ofFrac 1 512 * originL (mkEnv q r) g1).lo : ℤ) : ℝ) := by
      rw [← Int.cast_add]
      exact Int.cast_pos.mpr hmain
    unfold originH at hmain'
    dsimp only at hmain'
    have hRv : (hRem (mkEnv q r).V2 (mkEnv q r).V1 16 16 KT : ℝ) = R * 2 ^ 80 := by
      rw [hR, div_mul_cancel₀ _ (by positivity)]
    have e20 : (KT : ℤ) = 20 := rfl
    rw [Int.cast_sub, Int.cast_mul, e20, hRv] at hmain'
    have e21 : (((20 : ℤ)) : ℝ) = 20 := by norm_num
    rw [e21, Int.cast_sub] at hmain'
    have key : (0 : ℝ) < (HJ (data2 x2) (data1 x1) 1 t + G2J 1 t) * c * 2 ^ 80 := by
      have h5 : HJ (data2 x2) (data1 x1) 1 c -
          (∑ k ∈ Finset.range 18, |G (k + 1) (c + 1) * c ^ (k + 1)|) - 20 * R / c ≤
          HJ (data2 x2) (data1 x1) 1 t := by linarith only [hT', htail]
      have h6 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ c * 2 ^ 80 by positivity)
      have e22 : 20 * R / c * (c * 2 ^ 80) = 20 * (R * 2 ^ 80) := by
        have : c ≠ 0 := hc0.ne'
        field_simp
      rw [sub_mul, sub_mul, e22] at h6
      have h7 := mul_le_mul_of_nonneg_right hV (show (0 : ℝ) ≤ c * 2 ^ 80 by positivity)
      have h8 : (((RB.ofFrac 1 512 * originL (mkEnv q r) g1).lo : ℤ) : ℝ) ≤ L * (c * 2 ^ 80) := by
        refine hρL.trans (le_of_eq ?_); ring
      rw [add_mul, add_mul]
      linarith only [h6, h7, h8, h1v, hsum, hmain']
    unfold Fs
    rw [if_neg one_ne_zero]
    exact pos_of_mul_pos_left (pos_of_mul_pos_left key (by positivity)) hc0.le
  -- monotonicity
  set F : ℝ → ℝ := fun s => Hf (data2 x2) (data1 x1) s - T2 s with hF
  have hcont : ContinuousOn F (Icc 0 (1 / 256)) := by
    have h1 : Continuous (Hf (data2 x2) (data1 x1)) :=
      continuous_iff_continuousAt.mpr fun s => (LJ.hasDerivAt_Hf _ _ s).continuousAt
    have h2 : ContinuousOn T2 (Ici 0) := by
      unfold LJ.T2
      exact (ContinuousOn.mul (by fun_prop) continuousOn_VLhat).neg
    exact h1.continuousOn.sub (h2.mono Icc_subset_Ici_self)
  have hmono : StrictMonoOn F (Icc 0 (1 / 256)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun t ht => ?_
    rw [interior_Icc] at ht
    have htpos : 0 < t := ht.1
    have h1 := isJet_Fs 1 x1 x2 0 t htpos
    simp only [Nat.cast_zero, zero_add, one_mul] at h1
    have h2 : HasDerivAt F (Fs 1 x1 x2 1 t) t := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds htpos] with s hs
      exact (Fs_zero_dual x1 x2 hs).symm
    rw [h2.deriv]
    exact hderiv t ht
  have h := hmono (left_mem_Icc.mpr (by norm_num)) ⟨hy.le, hy1⟩ hy
  have h0 : F 0 = 0 := hF0
  rw [h0] at h
  exact sub_pos.mp h

end env

end LJCheck
