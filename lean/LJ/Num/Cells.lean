import LJ.Num.Target
import LJ.Num.Block

/-! Soundness of the cell checkers and of the residual check. -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (h Node X CardinalData Pmoment cardinalSeries cardinal K positiveData Q D
  Q_pos)
open LJ (data1 data2 extras Hf Hf' T1 T1' T2 T2' sys rhs)

attribute [local irreducible] mkA6 kappaR zetaR

set_option linter.unusedSectionVars false
variable [LJ.Pot] [PotB] [PotOk]

/-! ### The jets of `F₁` and `F₂` -/

noncomputable def HJ (p q : CardinalData) (k : ℕ) (s : ℝ) : ℝ := Hex p q k s 1

lemma Hex_eq_HJ (p q : CardinalData) (k : ℕ) (c ρ : ℝ) : Hex p q k c ρ = HJ p q k c * ρ ^ k := by
  unfold HJ Hex; rw [one_pow]; ring

lemma isJet_HJ (p q : CardinalData) : IsJet (HJ p q) := by
  intro k s _
  have h := ((OAI.SharpPlanar.cardinalSeries_hasDerivAt p k s).add
    (OAI.SharpPlanar.K_hasDerivAt q k s)).div_const (k.factorial : ℝ)
  have e : (fun s => HJ p q k s) =
      fun s => (cardinalSeries p k s + K q k s) / (k.factorial : ℝ) := by
    funext x; unfold HJ Hex; rw [one_pow, mul_one]
  change HasDerivAt (fun s => HJ p q k s) _ s
  rw [e]
  refine h.congr_deriv ?_
  unfold HJ Hex
  rw [one_pow, mul_one, Nat.factorial_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- `F₁` (`side = 0`) or `F₂` (`side ≠ 0`) as a jet. -/
noncomputable def Fs (side : ℕ) (x1 x2 : X) (k : ℕ) (s : ℝ) : ℝ :=
  if side = 0 then T1J k s - HJ (data1 x1) (data2 x2) k s
  else HJ (data2 x2) (data1 x1) k s + G2J k s

lemma isJet_Fs (side : ℕ) (x1 x2 : X) : IsJet (Fs side x1 x2) := by
  unfold Fs
  split
  · exact isJet_T1J.sub (isJet_HJ _ _)
  · exact (isJet_HJ _ _).add isJet_G2J

lemma HJ_zero (p q : CardinalData) (s : ℝ) : HJ p q 0 s = Hf p q s := by
  unfold HJ Hex Hf
  rw [OAI.SharpPlanar.cardinal_eq_cardinalSeries]
  simp

lemma HJ_one (p q : CardinalData) (s : ℝ) : HJ p q 1 s = Hf' p q s := by
  unfold HJ Hex Hf'; simp

lemma Fs_zero_direct (x1 x2 : X) {s : ℝ} (hs : 0 < s) :
    Fs 0 x1 x2 0 s = T1 s - Hf (data1 x1) (data2 x2) s := by
  unfold Fs; rw [if_pos rfl, T1J_zero hs.ne', HJ_zero]

lemma Fs_zero_dual (x1 x2 : X) {s : ℝ} (hs : 0 < s) :
    Fs 1 x1 x2 0 s = Hf (data2 x2) (data1 x1) s - T2 s := by
  unfold Fs; rw [if_neg one_ne_zero, G2J_zero hs, HJ_zero, sub_eq_add_neg]

/-- The exact solution interpolates at every node. -/
lemma Fs_node {x1 x2 : X} (hx : sys (x1, x2) = rhs) (side : ℕ) (n : Node) :
    Fs side x1 x2 0 n.val = 0 ∧ Fs side x1 x2 1 n.val = 0 := by
  have hn : (0 : ℝ) < (n.val : ℝ) := by exact_mod_cast n.property.1
  unfold sys rhs at hx
  have eq1 : ∀ ni, (data1 x1).x ni - OAI.SharpPlanar.S (data2 x2).x ni =
      LJ.jet (fun s => T1 s - K (extras (data2 x2)) 0 s)
        (fun s => T1' s - K (extras (data2 x2)) 1 s) ni := by
    intro ni
    have h := congrArg (fun z : X × X => (z.1 : Node × Bool → ℝ) ni) hx
    exact h
  have eq2 : ∀ ni, (data2 x2).x ni - OAI.SharpPlanar.S (data1 x1).x ni =
      LJ.jet (fun s => T2 s - K (extras (data1 x1)) 0 s)
        (fun s => T2' s - K (extras (data1 x1)) 1 s) ni := by
    intro ni
    have h := congrArg (fun z : X × X => (z.2 : Node × Bool → ℝ) ni) hx
    exact h
  have I1 := LJ.interpolation_of_eq (data1 x1) (data2 x2) T1 T1' eq1 n
  have I2 := LJ.interpolation_of_eq (data2 x2) (data1 x1) T2 T2' eq2 n
  unfold Fs
  split
  · rw [T1J_zero hn.ne', T1J_one hn, HJ_zero, HJ_one, I1.1, I1.2]
    exact ⟨sub_self _, sub_self _⟩
  · rw [G2J_zero hn, G2J_one hn, HJ_zero, HJ_one, I2.1, I2.2]
    exact ⟨add_neg_cancel _, add_neg_cancel _⟩

/-! ### Linearity in the coefficient lists -/

lemma cardinalSeries_sub (p p' : CardinalData) (hC : p.C = p'.C) (h0 : p.c₀ = p'.c₀)
    (hd : p.d₀ = p'.d₀) (k : ℕ) (s : ℝ) :
    cardinalSeries p k s - cardinalSeries p' k s =
      cardinalSeries (positiveData (p.x - p'.x)) k s := by
  unfold cardinalSeries positiveData
  dsimp only
  simp only [zero_mul, zero_add]
  rw [hC, h0, hd]
  have e : (∑' n : Node, ((p.x - p'.x) (n, false) * OAI.SharpPlanar.basisMoment false n.val k s +
        (p.x - p'.x) (n, true) * OAI.SharpPlanar.basisMoment true n.val k s)) =
      (∑' n : Node, (p.x (n, false) * OAI.SharpPlanar.basisMoment false n.val k s +
        p.x (n, true) * OAI.SharpPlanar.basisMoment true n.val k s)) -
      ∑' n : Node, (p'.x (n, false) * OAI.SharpPlanar.basisMoment false n.val k s +
        p'.x (n, true) * OAI.SharpPlanar.basisMoment true n.val k s) := by
    rw [← Summable.tsum_sub (OAI.SharpPlanar.cardinalSeries_summable p k s)
      (OAI.SharpPlanar.cardinalSeries_summable p' k s)]
    refine tsum_congr fun n => ?_
    simp only [lp.coeFn_sub, Pi.sub_apply]
    ring
  rw [e]
  ring

lemma K_sub (p p' : CardinalData) (hC : p.C = p'.C) (h0 : p.c₀ = p'.c₀)
    (hd : p.d₀ = p'.d₀) (k : ℕ) (s : ℝ) :
    K p k s - K p' k s = K (positiveData (p.x - p'.x)) k s := by
  have e : extras p = extras p' := by
    unfold extras; rw [hC, h0, hd]
  rw [LJ.Q_D_split p k s, LJ.Q_D_split p' k s, e]
  have h := OAI.SharpPlanar.K_positive_add (p.x - p'.x) p'.x k s
  rw [sub_add_cancel] at h
  rw [h]; ring

lemma HJ_sub (p p' q q' : CardinalData) (hC : p.C = p'.C) (h0 : p.c₀ = p'.c₀)
    (hd : p.d₀ = p'.d₀) (hC' : q.C = q'.C) (h0' : q.c₀ = q'.c₀) (hd' : q.d₀ = q'.d₀)
    (k : ℕ) (s ρ : ℝ) :
    HJ p q k s * ρ ^ k - HJ p' q' k s * ρ ^ k =
      (cardinalSeries (positiveData (p.x - p'.x)) k s + K (positiveData (q.x - q'.x)) k s) *
        ρ ^ k / (k.factorial : ℝ) := by
  rw [← cardinalSeries_sub p p' hC h0 hd, ← K_sub q q' hC' h0' hd']
  unfold HJ Hex
  rw [one_pow]; ring

/-! ### The environment -/

section
attribute [local irreducible] memo mkCtx

lemma mkEnv_X (q : Quad) (r : Coef × Coef) : (mkEnv q r).X = mkCtx q := by unfold mkEnv; rfl
lemma mkEnv_V1 (q : Quad) (r : Coef × Coef) : (mkEnv q r).V1 = bigV (list1 r.1) := by
  unfold mkEnv; rfl
lemma mkEnv_V2 (q : Quad) (r : Coef × Coef) : (mkEnv q r).V2 = bigV (list2 r.2) := by
  unfold mkEnv; rfl
lemma mkEnv_mu1 (q : Quad) (r : Coef × Coef) : (mkEnv q r).mu1 =
    memo (2 * nPt q) (muH (mkCtx q) (list1 r.1) (list2 r.2)
      (memo (6 * q.nq) (mass (mkCtx q) (list1 r.1)))
      (memo (6 * q.nq) (mass (mkCtx q) (list2 r.2)))) := by
  unfold mkEnv; dsimp only; rw [mkCtx_npt, mkCtx_nq]
lemma mkEnv_mu2 (q : Quad) (r : Coef × Coef) : (mkEnv q r).mu2 =
    memo (2 * nPt q) (muH (mkCtx q) (list2 r.2) (list1 r.1)
      (memo (6 * q.nq) (mass (mkCtx q) (list2 r.2)))
      (memo (6 * q.nq) (mass (mkCtx q) (list1 r.1)))) := by
  unfold mkEnv; dsimp only; rw [mkCtx_npt, mkCtx_nq]

end

attribute [local irreducible] memo mkCtx mkEnv

structure EnvOk (q : Quad) (r : Coef × Coef) : Prop where
  ctx : CtxOk q
  n1 : checkNorm r.1 = true
  n2 : checkNorm r.2 = true

lemma envOk_of_check (qs rs : String) (hq : checkQuad qs = true)
    (hc : checkCtx (parseQuad qs) = true) (hr : checkRef rs = true) :
    EnvOk (parseQuad qs) (parseRef rs) := by
  unfold checkRef at hr
  dsimp only at hr
  rw [Bool.and_eq_true] at hr
  exact ⟨ctxOk_of_check qs hq hc, hr.1, hr.2⟩

lemma extras1 (x : X) : |(data1 x).c₀| + |(data1 x).d₀| ≤ 10 := by
  exact LJ.Pot.data_le₁

lemma extras2 (x : X) : |(data2 x).c₀| + |(data2 x).d₀| ≤ 10 := by
  exact LJ.Pot.data_le₂

section env

variable {q : Quad} {r : Coef × Coef} (ok : EnvOk q r)

local notation "E" => mkEnv q r

include ok in
lemma normOk1 : NormOk (data1 (xref r.1)) r.1 ∧ nref r.1 ≤ 20 :=
  normOk_of_check ok.n1 (extras1 _)

include ok in
lemma normOk2 : NormOk (data2 (xref r.2)) r.2 ∧ nref r.2 ≤ 20 :=
  normOk_of_check ok.n2 (extras2 _)

include ok in
lemma mem_hJet1 {cn rn K k : ℕ} (hcn : cn ≤ 276 * 8192) (hrn : rn ≤ 8192) (hk : k < K)
    (hk1 : k ≤ 1 ∨ rn ≤ 1024) :
    (aget (hJet (mkEnv q r).X (mkEnv q r).mu1 cn rn K) k).Mem
      (HJ (data1 (xref r.1)) (data2 (xref r.2)) k ((cn : ℝ) / 8192) *
        ((rn : ℝ) / 8192) ^ k) := by
  have h := mem_hJet ok.ctx (rep1 r.1) (rep2 r.2) (normOk1 ok).1 (normOk2 ok).1 hcn hrn hk hk1
  rw [Hex_eq_HJ] at h
  rw [mkEnv_X, mkEnv_mu1]
  exact h

include ok in
lemma mem_hJet2 {cn rn K k : ℕ} (hcn : cn ≤ 276 * 8192) (hrn : rn ≤ 8192) (hk : k < K)
    (hk1 : k ≤ 1 ∨ rn ≤ 1024) :
    (aget (hJet (mkEnv q r).X (mkEnv q r).mu2 cn rn K) k).Mem
      (HJ (data2 (xref r.2)) (data1 (xref r.1)) k ((cn : ℝ) / 8192) *
        ((rn : ℝ) / 8192) ^ k) := by
  have h := mem_hJet ok.ctx (rep2 r.2) (rep1 r.1) (normOk2 ok).1 (normOk1 ok).1 hcn hrn hk hk1
  rw [Hex_eq_HJ] at h
  rw [mkEnv_X, mkEnv_mu2]
  exact h

include ok in
lemma mem_fJet {side cn rn K k : ℕ} {a : Array RB} (hcn0 : 0 < cn) (hcn : cn ≤ 276 * 8192)
    (hrn : rn ≤ 8192) (hK : K ≤ 24) (hk : k < K) (hk1 : k ≤ 1 ∨ rn ≤ 1024)
    (ha : fJet (mkEnv q r) side cn rn K = some a) :
    (aget a k).Mem (Fs side (xref r.1) (xref r.2) k ((cn : ℝ) / 8192) *
      ((rn : ℝ) / 8192) ^ k) := by
  unfold fJet at ha
  split at ha
  · rename_i hs
    have h1 := mem_hJet1 ok (cn := cn) (rn := rn) (K := K) (k := k) hcn hrn hk hk1
    rw [mkEnv_X] at ha h1
    dsimp only at ha
    rw [Option.some.injEq] at ha
    rw [← ha, aget_memo _ hk]
    unfold Fs
    rw [if_pos hs, sub_mul]
    exact RB.mem_sub (mem_t1Jet ok.ctx hcn0 hk hK) h1
  · rename_i hs
    have h2 := mem_hJet2 ok (cn := cn) (rn := rn) (K := K) (k := k) hcn hrn hk hk1
    rw [mkEnv_X] at ha h2
    split at ha
    · exact absurd ha (by simp)
    rename_i G hG
    dsimp only at ha
    rw [Option.some.injEq] at ha
    rw [← ha, aget_memo _ hk]
    unfold Fs
    rw [if_neg hs, add_mul]
    exact RB.mem_add h2 (mem_g2Jet ok.ctx hcn0 hk hK hG)

include ok in
lemma fRem_bound {side cn rn K : ℕ} {B : ℤ} (hrc : rn < cn) (hK : K ≤ 23)
    (hB : fRem (mkEnv q r) side cn rn K = some B) {x1 x2 : X}
    (h1 : ‖x1 - xref r.1‖ ≤ 1 / 10 ^ 7) (h2 : ‖x2 - xref r.2‖ ≤ 1 / 10 ^ 7) {s : ℝ}
    (hs : ((cn - rn : ℕ) : ℝ) / 8192 ≤ s) (hs2 : s ≤ ((cn + rn : ℕ) : ℝ) / 8192) :
    |Fs side x1 x2 K s| * ((rn : ℝ) / 8192) ^ K * 2 ^ 80 ≤ (B : ℝ) := by
  set ρ : ℝ := (rn : ℝ) / 8192 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρK : 0 ≤ ρ ^ K := pow_nonneg hρ0 K
  have hH : ∀ {L₁ L₂ : ListD} {p₁ p₂ : CardinalData}, Rep L₁ p₁ → Rep L₂ p₂ →
      ∀ (y₁ y₂ : CardinalData), y₁.C = p₁.C → y₁.c₀ = p₁.c₀ → y₁.d₀ = p₁.d₀ → y₂.C = p₂.C →
      y₂.c₀ = p₂.c₀ → y₂.d₀ = p₂.d₀ → ‖y₁.x - xref L₁.co‖ ≤ 1 / 10 ^ 7 →
      ‖y₂.x - xref L₂.co‖ ≤ 1 / 10 ^ 7 →
      |HJ y₁ y₂ K s| * ρ ^ K * 2 ^ 80 ≤ (hRem (bigV L₁) (bigV L₂) cn rn K : ℝ) := by
    intro L₁ L₂ p₁ p₂ r₁ r₂ y₁ y₂ a1 a2 a3 b1 b2 b3 c1 c2
    have v1 : Vval y₁ L₁.co = Vval p₁ L₁.co := by unfold Vval; rw [a1, a2, a3]
    have v2 : Vval y₂ L₂.co = Vval p₂ L₂.co := by unfold Vval; rw [b1, b2, b3]
    have m1 : (bigV L₁).Mem (Vval y₁ L₁.co) := v1 ▸ mem_bigV r₁
    have m2 : (bigV L₂).Mem (Vval y₂ L₂.co) := v2 ▸ mem_bigV r₂
    have h := hRem_bound m1 m2 c1 c2 hK (le_of_lt hrc) hs
    rw [Hex_eq_HJ, abs_mul, abs_of_nonneg hρK] at h
    exact h
  unfold fRem at hB
  rw [mkEnv_X, mkEnv_V1, mkEnv_V2] at hB
  split at hB
  · rename_i hside
    rw [Option.some.injEq] at hB
    rw [← hB, Int.cast_add]
    unfold Fs
    rw [if_pos hside]
    have hT := t1Rem_bound ok.ctx (rn := rn) (cn := cn) (K := K) hrc hK hs
    have hH' := hH (rep1 r.1) (rep2 r.2) (data1 x1) (data2 x2) rfl rfl rfl rfl rfl rfl h1 h2
    refine le_trans ?_ (add_le_add hT hH')
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (abs_sub (T1J K s) (HJ (data1 x1) (data2 x2) K s)) hρK) (show (0 : ℝ) ≤ 2 ^ 80 by positivity)
    refine this.trans (le_of_eq ?_)
    ring
  · rename_i hside
    split at hB
    · exact absurd hB (by simp)
    rename_i G hG
    rw [Option.some.injEq] at hB
    rw [← hB, Int.cast_add]
    unfold Fs
    rw [if_neg hside]
    have hT := g2Rem_bound ok.ctx hrc hK hG hs hs2
    have hH' := hH (rep2 r.2) (rep1 r.1) (data2 x2) (data1 x1) rfl rfl rfl rfl rfl rfl h2 h1
    refine le_trans ?_ (add_le_add hT hH')
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (abs_add_le (HJ (data2 x2) (data1 x1) K s) (G2J K s)) hρK)
      (show (0 : ℝ) ≤ 2 ^ 80 by positivity)
    refine this.trans (le_of_eq ?_)
    ring

include ok in
lemma Fs_err {side cn rn K k : ℕ} (hk : k < K) (hK : K ≤ 24) {x1 x2 : X}
    (h1 : ‖x1 - xref r.1‖ ≤ 1 / 10 ^ 7) (h2 : ‖x2 - xref r.2‖ ≤ 1 / 10 ^ 7) :
    |Fs side x1 x2 k ((cn : ℝ) / 8192) * ((rn : ℝ) / 8192) ^ k -
        Fs side (xref r.1) (xref r.2) k ((cn : ℝ) / 8192) * ((rn : ℝ) / 8192) ^ k| * 2 ^ 80 ≤
      ((aget (hErr cn rn K) k : ℤ) : ℝ) := by
  set c : ℝ := (cn : ℝ) / 8192 with hc
  set ρ : ℝ := (rn : ℝ) / 8192 with hρ
  unfold Fs
  split
  · have e : (T1J k c - HJ (data1 x1) (data2 x2) k c) * ρ ^ k -
        (T1J k c - HJ (data1 (xref r.1)) (data2 (xref r.2)) k c) * ρ ^ k =
        -(HJ (data1 x1) (data2 x2) k c * ρ ^ k -
          HJ (data1 (xref r.1)) (data2 (xref r.2)) k c * ρ ^ k) := by ring
    rw [e, abs_neg, HJ_sub _ _ _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
    exact hErr_bound hk hK h1 h2
  · have e : (HJ (data2 x2) (data1 x1) k c + G2J k c) * ρ ^ k -
        (HJ (data2 (xref r.2)) (data1 (xref r.1)) k c + G2J k c) * ρ ^ k =
        HJ (data2 x2) (data1 x1) k c * ρ ^ k -
          HJ (data2 (xref r.2)) (data1 (xref r.1)) k c * ρ ^ k := by ring
    rw [e, HJ_sub _ _ _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)]
    exact hErr_bound hk hK h2 h1

/-- The two closeness hypotheses on the exact solution. -/
def Close (r : Coef × Coef) (x1 x2 : X) : Prop :=
  ‖x1 - xref r.1‖ ≤ 1 / 10 ^ 7 ∧ ‖x2 - xref r.2‖ ≤ 1 / 10 ^ 7

lemma cellOk_spec {cn rn : ℕ} (h : cellOk cn rn = true) :
    0 < rn ∧ rn < cn ∧ rn ≤ 1024 ∧ cn + rn ≤ 737280 := by
  unfold cellOk at h
  simp only [Bool.and_eq_true, decide_eq_true_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

include ok in
lemma cellData {side cn rn : ℕ} (hc : cellOk cn rn = true) {a : Array RB} {B : ℤ}
    (ha : fJet (mkEnv q r) side cn rn KT = some a) (hB : fRem (mkEnv q r) side cn rn KT = some B)
    {x1 x2 : X} (hx : Close r x1 x2) :
    CellData (Fs side x1 x2) ((cn : ℝ) / 8192) ((rn : ℝ) / 8192) a (hErr cn rn KT) B KT := by
  obtain ⟨h0, h1, h2, h3⟩ := cellOk_spec hc
  have hKT : KT = 20 := rfl
  refine ⟨fun k hk => ?_, fun y hy => ?_⟩
  · exact ⟨_, mem_fJet ok (by omega) (by omega) (by omega) (by omega) hk (Or.inr h2) ha,
      Fs_err ok hk (by omega) hx.1 hx.2⟩
  · have e1 : ((cn - rn : ℕ) : ℝ) / 8192 = (cn : ℝ) / 8192 - (rn : ℝ) / 8192 := by
      rw [Nat.cast_sub h1.le]; ring
    have e2 : ((cn + rn : ℕ) : ℝ) / 8192 = (cn : ℝ) / 8192 + (rn : ℝ) / 8192 := by
      rw [Nat.cast_add]; ring
    exact fRem_bound ok h1 (by omega) hB hx.1 hx.2 (e1 ▸ hy.1) (e2 ▸ hy.2)

lemma cell_pos_radius {cn rn : ℕ} (h0 : 0 < rn) (h1 : rn < cn) :
    0 < (rn : ℝ) / 8192 ∧ (rn : ℝ) / 8192 < (cn : ℝ) / 8192 := by
  have h0' : (0 : ℝ) < rn := by exact_mod_cast h0
  have h1' : (rn : ℝ) < cn := by exact_mod_cast h1
  exact ⟨by positivity, div_lt_div_of_pos_right h1' (by norm_num)⟩

include ok in
lemma valCheck_sound {side cn rn : ℕ} (h : valCheck (mkEnv q r) side cn rn = true)
    {x1 x2 : X} (hx : Close r x1 x2) {s : ℝ}
    (hs : s ∈ Icc ((cn : ℝ) / 8192 - (rn : ℝ) / 8192) ((cn : ℝ) / 8192 + (rn : ℝ) / 8192)) :
    0 < Fs side x1 x2 0 s := by
  unfold valCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  split at h
  · rename_i a B ha hB
    rw [decide_eq_true_iff] at h
    obtain ⟨h0, h1, _, _⟩ := cellOk_spec hc
    obtain ⟨p1, p2⟩ := cell_pos_radius h0 h1
    exact pos_of_lbVal (isJet_Fs side x1 x2) p1 p2 (by decide) (cellData ok hc ha hB hx) h hs
  · exact absurd h (by simp)

include ok in
lemma secondCheck_sound {side cn rn : ℕ} (h : secondCheck (mkEnv q r) side cn rn = true)
    {x1 x2 : X} (hx : Close r x1 x2) (z0 : Fs side x1 x2 0 ((cn : ℝ) / 8192) = 0)
    (z1 : Fs side x1 x2 1 ((cn : ℝ) / 8192) = 0) {s : ℝ}
    (hs : s ∈ Icc ((cn : ℝ) / 8192 - (rn : ℝ) / 8192) ((cn : ℝ) / 8192 + (rn : ℝ) / 8192))
    (hne : s ≠ (cn : ℝ) / 8192) : 0 < Fs side x1 x2 0 s := by
  unfold secondCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  split at h
  · rename_i a B ha hB
    rw [decide_eq_true_iff] at h
    obtain ⟨h0, h1, _, _⟩ := cellOk_spec hc
    obtain ⟨p1, p2⟩ := cell_pos_radius h0 h1
    exact pos_of_lbSecond (isJet_Fs side x1 x2) p1 p2 (by decide) (cellData ok hc ha hB hx) h
      z0 z1 hs hne
  · exact absurd h (by simp)

include ok in
lemma checkReg_sound {side : ℕ} {x1 x2 : X} (hx : Close r x1 x2) :
    ∀ (f lo hi : ℕ), checkReg (mkEnv q r) side f lo hi = true →
      ∀ s ∈ Icc ((lo : ℝ) / 4096) ((hi : ℝ) / 4096), 0 < Fs side x1 x2 0 s := by
  intro f
  induction f with
  | zero => intro lo hi h; simp [checkReg] at h
  | succ f ih =>
    intro lo hi h s hs
    rw [checkReg, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨_, h⟩ | ⟨⟨_, h1⟩, h2⟩
    · have hlh : lo ≤ hi := by
        have := (cellOk_spec (by
          unfold valCheck at h
          rw [Bool.and_eq_true] at h
          exact h.1)).1
        omega
      refine valCheck_sound ok h hx ?_
      have e1 : ((lo + hi : ℕ) : ℝ) / 8192 - ((hi - lo : ℕ) : ℝ) / 8192 = (lo : ℝ) / 4096 := by
        rw [Nat.cast_add, Nat.cast_sub hlh]; ring
      have e2 : ((lo + hi : ℕ) : ℝ) / 8192 + ((hi - lo : ℕ) : ℝ) / 8192 = (hi : ℝ) / 4096 := by
        rw [Nat.cast_add, Nat.cast_sub hlh]; ring
      rw [e1, e2]; exact hs
    · rcases le_total s ((((lo + hi) / 2 : ℕ) : ℝ) / 4096) with hm | hm
      · exact ih _ _ h1 s ⟨hs.1, hm⟩
      · exact ih _ _ h2 s ⟨hm, hs.2⟩

lemma nodeRad_spec {E' : Env} {side m : ℕ} (h : 0 < nodeRad E' side m) :
    (nodeRad E' side m = 1024 ∨ nodeRad E' side m = 512 ∨ nodeRad E' side m = 256) ∧
      secondCheck E' side (8192 * m) (nodeRad E' side m) = true := by
  unfold nodeRad at h ⊢
  split at h
  · rename_i h1
    rw [if_pos h1]
    exact ⟨Or.inl rfl, h1⟩
  · rename_i h1
    split at h
    · rename_i h2
      rw [if_neg h1, if_pos h2]
      exact ⟨Or.inr (Or.inl rfl), h2⟩
    · rename_i h2
      split at h
      · rename_i h3
        rw [if_neg h1, if_neg h2, if_pos h3]
        exact ⟨Or.inr (Or.inr rfl), h3⟩
      · omega

include ok in
/-- Positivity on the whole range covered by `checkCover`. -/
theorem checkCover_sound {side : ℕ} {x1 x2 : X} (hx : Close r x1 x2)
    (hsys : sys (x1, x2) = rhs) :
    ∀ (nodes : List ℕ) (prev stop : ℕ), (∀ m ∈ nodes, 0 < m ∧ m % 12 ∈ OAI.SharpPlanar.residues) →
      checkCover (mkEnv q r) side prev nodes stop = true →
      ∀ s ∈ Icc ((prev : ℝ) / 4096) ((stop : ℝ) / 4096), (∀ n : Node, s ≠ (n.val : ℝ)) →
        0 < Fs side x1 x2 0 s := by
  intro nodes
  induction nodes with
  | nil =>
    intro prev stop _ h s hs _
    exact checkReg_sound ok hx _ _ _ h s hs
  | cons m rest ih =>
    intro prev stop hm h s hs hne
    rw [checkCover] at h
    simp only [Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨⟨hr, hreg⟩, hrest⟩ := h
    obtain ⟨hval, hsec⟩ := nodeRad_spec hr
    set ρ := nodeRad (mkEnv q r) side m with hρ
    have hmn := hm m (by simp)
    set n : Node := ⟨m, hmn⟩ with hn
    have hm1 : 1 ≤ m := hmn.1
    have hρ2 : ρ = 2 * (ρ / 2) ∧ ρ / 2 ≤ 512 := by
      rcases hval with h | h | h <;> rw [h] <;> omega
    have hsub : ρ / 2 ≤ 4096 * m := by omega
    have elo : ((4096 * m - ρ / 2 : ℕ) : ℝ) / 4096 = (m : ℝ) - (ρ : ℝ) / 8192 := by
      rw [Nat.cast_sub hsub]
      have : (ρ : ℝ) = 2 * ((ρ / 2 : ℕ) : ℝ) := by exact_mod_cast hρ2.1
      rw [this]; push_cast; ring
    have ehi : ((4096 * m + ρ / 2 : ℕ) : ℝ) / 4096 = (m : ℝ) + (ρ : ℝ) / 8192 := by
      rw [Nat.cast_add]
      have : (ρ : ℝ) = 2 * ((ρ / 2 : ℕ) : ℝ) := by exact_mod_cast hρ2.1
      rw [this]; push_cast; ring
    have ec : ((8192 * m : ℕ) : ℝ) / 8192 = (m : ℝ) := by
      rw [Nat.cast_mul]; push_cast; ring
    rcases le_or_gt s (((4096 * m - ρ / 2 : ℕ) : ℝ) / 4096) with h1 | h1
    · exact checkReg_sound ok hx _ _ _ hreg s ⟨hs.1, h1⟩
    · rcases le_or_gt s (((4096 * m + ρ / 2 : ℕ) : ℝ) / 4096) with h2 | h2
      · have hnode := Fs_node hsys side n
        have hnv : ((n.val : ℕ) : ℝ) = (m : ℝ) := rfl
        rw [hnv] at hnode
        refine secondCheck_sound ok hsec hx (by rw [ec]; exact hnode.1)
          (by rw [ec]; exact hnode.2) ?_ ?_
        · rw [ec, ← elo, ← ehi]; exact ⟨h1.le, h2⟩
        · rw [ec]; exact hne n
      · exact ih _ _ (fun m' hm' => hm m' (by simp [hm'])) hrest s ⟨h2.le, hs.2⟩ hne

/-! ### The residual at the nodes -/

include ok in
lemma resTerm_sound {side m : ℕ} (hm0 : 0 < m) (hm : m % 12 ∈ OAI.SharpPlanar.residues)
    (hm276 : m ≤ 276) (hqr : ∀ k < 12, (qR k).pos = true)
    (hsmall : resTerm (mkEnv q r) side m ≤ unit / 10000000000) :
    (|Fs side (xref r.1) (xref r.2) 0 m / Q m| +
      |(Fs side (xref r.1) (xref r.2) 1 m - D m * Fs side (xref r.1) (xref r.2) 0 m) / Q m|) *
        2 ^ 80 ≤ (resTerm (mkEnv q r) side m : ℝ) := by
  unfold resTerm at hsmall ⊢
  cases hf : fJet (mkEnv q r) side (8192 * m) 8192 2 with
  | none =>
    rw [hf] at hsmall
    dsimp only at hsmall
    exact absurd hsmall (by decide)
  | some a =>
    dsimp only
    have hcn0 : 0 < 8192 * m := by omega
    have hcn : 8192 * m ≤ 276 * 8192 := by omega
    have h0 := mem_fJet ok hcn0 hcn le_rfl (by norm_num : 2 ≤ 24) (by norm_num : 0 < 2)
      (Or.inl (by norm_num)) hf
    have h1 := mem_fJet ok hcn0 hcn le_rfl (by norm_num : 2 ≤ 24) (by norm_num : 1 < 2)
      (Or.inl le_rfl) hf
    have ec : ((8192 * m : ℕ) : ℝ) / 8192 = (m : ℝ) := by
      rw [Nat.cast_mul]; push_cast; ring
    have er : ((8192 : ℕ) : ℝ) / 8192 = 1 := by norm_num
    rw [ec, er, one_pow, mul_one] at h0 h1
    have h12 : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
    have hiq := RB.mem_inv (mem_qR m hm) (hqr _ h12)
    have hD := mem_dR m hm
    have a0 := RB.abs_le_absHi (RB.mem_mul h0 hiq)
    have a1 := RB.abs_le_absHi (RB.mem_mul (RB.mem_sub h1 (RB.mem_mul hD h0)) hiq)
    rw [div_eq_mul_inv, div_eq_mul_inv, add_mul, Int.cast_add]
    exact add_le_add a0 a1

end env

end LJCheck
