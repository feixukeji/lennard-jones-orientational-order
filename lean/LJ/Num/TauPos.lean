import LJ.Num.TauCover
import LJ.Num.TauTail
import LJ.Num.TauResS

/-! Positivity of a convex combination of rows on the whole half line (one-parameter family). -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (Node X CardinalData positiveData residues)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

/-- A row together with its parameters. -/
structure RowInst where
  R : Row
  t : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  sl : ℝ
  co : List (ℕ × ℝ)

namespace RowInst

/-- The comparison target of the row. -/
noncomputable def T (I : RowInst) (k : ℕ) (s : ℝ) : ℝ :=
  if I.R.hasT then tgJ I.t I.A I.B I.C k s else 0

/-- The combination of fundamental functions of the row, with the part of the far nodes. -/
noncomputable def G (I : RowInst) (x : ℕ → X × X) (y1 y2 : X) (k : ℕ) (s : ℝ) : ℝ :=
  combJ x I.co k s + HJ (positiveData y1) (positiveData y2) k s

structure Ok (I : RowInst) (z : ℝ) : Prop where
  mem : I.R ∈ allRows
  row : RowAt I.R z I.t I.A I.B I.C I.co I.sl

lemma isJetA_T (I : RowInst) : IsJetA I.T := by
  unfold T
  by_cases h : I.R.hasT = true
  · simp only [if_pos h]; exact isJet_tgJ _ _ _ _
  · simp only [if_neg h]
    intro k x
    simpa using hasDerivAt_const x (0 : ℝ)

lemma isJetA_G (I : RowInst) (x : ℕ → X × X) (y1 y2 : X) : IsJetA (I.G x y1 y2) :=
  (isJetA_combJ x I.co).add (isJetA_HJ _ _)

end RowInst

/-- The properties given by the checks, for the comparison target `T` and the rest `G`. -/
def FGood (org : ℕ) (secT : Bool) (T G : ℕ → ℝ → ℝ) (sl : ℝ) (mode : ℕ) (s : ℝ) : Prop :=
  match mode with
  | 0 => if org = 0 then 0 < T 0 s + G 0 s else if org = 1 then 0 < T 1 s + G 1 s
      else -1000 < G 1 s
  | 1 => 0 < T 0 s + G 0 s
  | 2 => 0 < T 2 s + G 2 s
  | _ => if secT then 0 < T 2 s + G 2 s else sl < 2 * G 2 s

lemma fgood_of_rowGood {I : RowInst} {x : ℕ → X × X} {y1 y2 : X} {mode : ℕ} {s : ℝ}
    (horg : I.R.org ≤ 2) (hm : mode ≤ 3)
    (h : RowGood mode I.R (fun u => rowF u I.t I.A I.B I.C x I.co y1 y2) I.sl s) :
    FGood I.R.org I.R.secT I.T (I.G x y1 y2) I.sl mode s := by
  have rH : ∀ k s, rowF I.R.hasT I.t I.A I.B I.C x I.co y1 y2 k s = I.T k s + I.G x y1 y2 k s := by
    intro k s; unfold rowF RowInst.T RowInst.G; ring
  have rN : ∀ k s, rowF false I.t I.A I.B I.C x I.co y1 y2 k s = I.G x y1 y2 k s := by
    intro k s; unfold rowF RowInst.G; simp
  unfold RowGood at h
  rcases mode with _ | _ | _ | m
  · change (if I.R.org = 0 then _ else if I.R.org = 1 then _ else _) at h
    change (if I.R.org = 0 then _ else if I.R.org = 1 then _ else _)
    by_cases h0 : I.R.org = 0
    · have hu : useTgt 0 I.R = I.R.hasT := by unfold useTgt; simp [h0]
      rw [if_pos h0] at h ⊢
      rw [hu] at h
      dsimp only at h
      rwa [rH] at h
    by_cases h1 : I.R.org = 1
    · have hu : useTgt 0 I.R = I.R.hasT := by unfold useTgt; simp [h1]
      rw [if_neg h0, if_pos h1] at h ⊢
      rw [hu] at h
      dsimp only at h
      rwa [rH] at h
    · have h2 : I.R.org = 2 := by omega
      have hu : useTgt 0 I.R = false := by unfold useTgt; simp [h2]
      rw [if_neg h0, if_neg h1] at h ⊢
      rw [hu] at h
      dsimp only at h
      rwa [rN] at h
  · have hu : useTgt 1 I.R = I.R.hasT := by unfold useTgt; simp
    change 0 < I.T 0 s + I.G x y1 y2 0 s
    rw [zero_add, hu] at h
    change 0 < rowF I.R.hasT I.t I.A I.B I.C x I.co y1 y2 0 s at h
    rwa [rH] at h
  · have hu : useTgt 2 I.R = I.R.hasT := by unfold useTgt; simp
    change 0 < I.T 2 s + I.G x y1 y2 2 s
    rw [zero_add, one_add_one_eq_two, hu] at h
    change 0 < rowF I.R.hasT I.t I.A I.B I.C x I.co y1 y2 2 s at h
    rwa [rH] at h
  · change (if I.R.secT then _ else _) at h
    change (if I.R.secT then _ else _)
    by_cases hs : I.R.secT = true
    · have hu : useTgt (m + 1 + 1 + 1) I.R = I.R.hasT := by unfold useTgt; simp [hs]
      rw [if_pos hs] at h ⊢
      rw [hu] at h
      dsimp only at h
      rwa [rH] at h
    · obtain rfl : m = 0 := by omega
      have hu : useTgt 3 I.R = false := by unfold useTgt; simp [hs]
      rw [if_neg hs] at h ⊢
      rw [zero_add, one_add_one_eq_two, show 2 + 1 = 3 from rfl, hu] at h
      dsimp only at h
      rwa [rN] at h

/-! ### Convex combinations -/

lemma conv_lt {a b c d l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (h1 : l + m = 1) (hac : a < c)
    (hbd : b < d) : l * a + m * b < l * c + m * d := by
  rcases hl.eq_or_lt with h | h
  · have : m = 1 := by linarith
    rw [← h, this]; linarith
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hac h)
      (mul_le_mul_of_nonneg_left hbd.le hm)

lemma fgood_conv {org : ℕ} {secT : Bool} {T G T' G' : ℕ → ℝ → ℝ} {sl sl' l m : ℝ} (hl : 0 ≤ l)
    (hm : 0 ≤ m) (h1 : l + m = 1) {mode : ℕ} {s : ℝ} (h : FGood org secT T G sl mode s)
    (h' : FGood org secT T' G' sl' mode s) :
    FGood org secT (fun k s => l * T k s + m * T' k s) (fun k s => l * G k s + m * G' k s)
      (l * sl + m * sl') mode s := by
  have key : ∀ k, 0 < T k s + G k s → 0 < T' k s + G' k s →
      0 < l * T k s + m * T' k s + (l * G k s + m * G' k s) := fun k a b => by
    have := conv_lt hl hm h1 a b
    linarith
  rcases mode with _ | _ | _ | n
  · change (if org = 0 then _ else if org = 1 then _ else _) at h h' ⊢
    split_ifs at h h' ⊢ with g0 g1
    · exact key 0 h h'
    · exact key 1 h h'
    · have := conv_lt hl hm h1 h h'
      dsimp only
      linarith
  · exact key 0 h h'
  · exact key 2 h h'
  · change (if secT then _ else _) at h h' ⊢
    split_ifs at h h' ⊢ with g0
    · exact key 2 h h'
    · have := conv_lt hl hm h1 h h'
      dsimp only
      linarith

/-! ### Positivity -/

/-- The consequences of the checks for a combination of rows. -/
structure Facts (org : ℕ) (secT : Bool) (T G : ℕ → ℝ → ℝ) (sl : ℝ) : Prop where
  jT : IsJetA T
  jG : IsJetA G
  origin : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 32 → FGood org secT T G sl 0 s
  cover : ∀ s : ℝ, 1 / 32 ≤ s → s ≤ 179 / 2 → CoverG (FGood org secT T G sl) s

section facts

variable {qs rs : String} (ok : TEnvOk (parseQuad qs) (parseRefT rs)) (hc : TauChecks qs rs)
  {z : ℝ} (hz : |z| ≤ 1) {x : ℕ → X × X} (hx : CloseT (parseRefT rs) x) {y1 y2 : X}
  (hy1 : ‖y1‖ ≤ 4 / 10 ^ 8) (hy2 : ‖y2‖ ≤ 4 / 10 ^ 8)

include ok hc hz hx hy1 hy2

theorem facts_conv {I J : RowInst} (hI : I.Ok z) (hJ : J.Ok z) (horg : I.R.org ≤ 2)
    (e1 : J.R.org = I.R.org) (e2 : J.R.secT = I.R.secT) {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h1 : l + m = 1) :
    Facts I.R.org I.R.secT (fun k s => l * I.T k s + m * J.T k s)
      (fun k s => l * I.G x y1 y2 k s + m * J.G x y1 y2 k s) (l * I.sl + m * J.sl) := by
  have hG : RegOk (mkTEnv (parseQuad qs) (parseRefT rs)) allRows
      (fun mode s => mode ≤ 3 → FGood I.R.org I.R.secT (fun k s => l * I.T k s + m * J.T k s)
        (fun k s => l * I.G x y1 y2 k s + m * J.G x y1 y2 k s) (l * I.sl + m * J.sl) mode s) := by
    intro mode f lo hi h s hs hmode
    have h2 := fgood_of_rowGood horg hmode
      (tauReg_sound ok hz hx hI.mem hI.row hy1 hy2 f lo hi h s hs)
    have h3 := fgood_of_rowGood (e1 ▸ horg) hmode
      (tauReg_sound ok hz hx hJ.mem hJ.row hy1 hy2 f lo hi h s hs)
    rw [e1, e2] at h3
    exact fgood_conv hl hm h1 h2 h3
  refine ⟨fun k s => ?_, fun k s => ?_, fun s a b => origin_all hG hc a b (by norm_num),
    fun s a b => ?_⟩
  · exact (((I.isJetA_T k s).const_mul l).add ((J.isJetA_T k s).const_mul m)).congr_deriv (by ring)
  · exact (((I.isJetA_G x y1 y2 k s).const_mul l).add
      ((J.isJetA_G x y1 y2 k s).const_mul m)).congr_deriv (by ring)
  · rcases cover_all hG hc a b with h | ⟨n, h0, h2, h3, h4⟩
    · exact Or.inl (h (by norm_num))
    · exact Or.inr ⟨n, h0, h2, h3, fun y hy => h4 y hy (by split <;> norm_num)⟩

theorem facts_single {I : RowInst} (hI : I.Ok z) (horg : I.R.org ≤ 2) :
    Facts I.R.org I.R.secT I.T (I.G x y1 y2) I.sl := by
  have h := facts_conv ok hc hz hx hy1 hy2 hI hI horg rfl rfl zero_le_one le_rfl (add_zero 1)
  simpa using h

omit hc in
lemma tail_single (hc : TauChecks qs rs) (hP : checkPCore (mkCtx (parseQuad qs)) = true)
    {I : RowInst} (hI : I.Ok z) {U : ℕ → ℝ → ℝ} (hU : IsJetA U)
    (hfar : ∀ s : ℝ, 179 / 2 ≤ s → |2 * U 2 s| ≤ 1 / 1000)
    (hnode : ∀ n : Node, 13 ≤ n.val → ∀ k < 2, U k n.val + I.G x y1 y2 k n.val = 0)
    {s : ℝ} (hs : 179 / 2 ≤ s) (hne : ∀ n : Node, s ≠ (n.val : ℝ)) :
    0 < U 0 s + I.G x y1 y2 0 s := by
  have ht : rowTail (parseRefT rs) I.R = true := by
    have h := hc.tail
    unfold tauTailOk at h
    dsimp only at h
    exact List.all_eq_true.mp h I.R hI.mem
  have h := row_tail hz hI.row.co ok.ctx hP ht hx hy1 hy2 hU hfar
    (fun n hn k hk => by rw [add_assoc]; exact hnode n (by omega) k hk) hs hne
  rwa [add_assoc] at h

end facts

lemma node_ge_three {m : ℕ} (hm : m % 12 ∈ residues) (h0 : 0 < m) (h1 : m ≠ 1) : 3 ≤ m := by
  simp only [OAI.SharpPlanar.residues, Finset.mem_insert, Finset.mem_singleton] at hm
  omega

/-- What the true target `U` has to satisfy. -/
structure TrueTgt (org : ℕ) (secT : Bool) (T : ℕ → ℝ → ℝ) (sl : ℝ) (U : ℕ → ℝ → ℝ) : Prop where
  jet : IsJetA U
  val : ∀ s : ℝ, 0 ≤ s → s ≤ 179 / 2 → T 0 s ≤ U 0 s
  sec1 : ∀ s : ℝ, |s - 1| ≤ 1 / 16 → T 0 s + (U 0 1 - T 0 1) + (U 1 1 - T 1 1) * (s - 1) ≤ U 0 s
  sec3 : ∀ s : ℝ, 23 / 8 ≤ s → if secT then T 2 s ≤ U 2 s else -sl ≤ 2 * U 2 s
  org1 : org = 1 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 32 → T 1 s ≤ U 1 s
  org2 : org = 2 → ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 32 → 1000 * s ≤ U 0 s - U 0 0

/-- The comparison target is the true target. -/
lemma trueTgt_self {org : ℕ} {T : ℕ → ℝ → ℝ} {sl : ℝ} (hT : IsJetA T) (h2 : org ≠ 2) :
    TrueTgt org true T sl T :=
  ⟨hT, fun _ _ _ => le_rfl, fun _ _ => by simp, fun _ _ => by simp, fun _ _ _ _ => le_rfl,
    fun h => absurd h h2⟩

lemma Facts.pos_zero {org : ℕ} {secT : Bool} {T G : ℕ → ℝ → ℝ} {sl : ℝ}
    (hF : Facts org secT T G sl) (horg : org = 0) {U : ℕ → ℝ → ℝ} (hU : TrueTgt org secT T sl U) :
    0 < U 0 0 + G 0 0 := by
  have h := hF.origin 0 le_rfl (by norm_num)
  change (if org = 0 then _ else _) at h
  rw [if_pos horg] at h
  linarith [hU.val 0 le_rfl (by norm_num)]

/-- Quadratic growth at the first shell. -/
lemma Facts.quad {org : ℕ} {secT : Bool} {T G : ℕ → ℝ → ℝ} {sl : ℝ} (hF : Facts org secT T G sl)
    {U : ℕ → ℝ → ℝ} (hU : TrueTgt org secT T sl U) (e0 : U 0 1 + G 0 1 = 0)
    (e1 : U 1 1 + G 1 1 = 0) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ s : ℝ, |s - 1| ≤ ρ → c * (s - 1) ^ 2 ≤ U 0 s + G 0 s := by
  obtain ⟨m, hm0, hmr, hsm, hcell⟩ := (hF.cover 1 (by norm_num) (by norm_num)).resolve_left
    (fun h => by
      change 0 < T 0 1 + G 0 1 at h
      linarith [hU.val 1 (by norm_num) (by norm_num)])
  have h1 : m = 1 := by
    by_contra h
    have h3 := node_ge_three hmr hm0 h
    have h3' : (3 : ℝ) ≤ m := by exact_mod_cast h3
    have h4 := (abs_le.mp hsm).1
    have h5 : (tauRad m : ℝ) / 4096 = 1 / 8 := by unfold tauRad; rw [if_neg h]; norm_num
    rw [h5] at h4
    linarith
  subst h1
  set ρ : ℝ := (tauRad 1 : ℝ) / 4096 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; unfold tauRad; norm_num
  have hρ1 : ρ ≤ 1 / 16 := by rw [hρ]; unfold tauRad; norm_num
  have hj : IsJetA fun k s => T k s + G k s := hF.jT.add hF.jG
  have c2 : Continuous fun s => T 2 s + G 2 s :=
    continuous_iff_continuousAt.mpr fun y => (hj 2 y).continuousAt
  obtain ⟨y0, hy0, hmin⟩ := (isCompact_Icc (a := 1 - ρ) (b := 1 + ρ)).exists_isMinOn
    ⟨1, by constructor <;> linarith⟩ c2.continuousOn
  have hsec : ∀ y : ℝ, |y - 1| ≤ ρ → 0 < T 2 y + G 2 y := fun y hy => by
    have h4 := hcell y (by rw [Nat.cast_one]; exact hy)
    rw [if_pos rfl] at h4
    exact h4
  have hc0 : 0 < T 2 y0 + G 2 y0 :=
    hsec y0 (by rw [abs_le]; constructor <;> linarith [hy0.1, hy0.2])
  set c : ℝ := (T 2 y0 + G 2 y0) / 2 with hc
  refine ⟨c, ρ, by positivity, hρ0, fun s hs => ?_⟩
  by_cases hs1 : s = 1
  · subst hs1; rw [e0]; norm_num
  set L : ℕ → ℝ → ℝ := fun k s => match k with
    | 0 => (U 0 1 - T 0 1) + (U 1 1 - T 1 1) * (s - 1) - c * (s - 1) ^ 2
    | 1 => U 1 1 - T 1 1 - 2 * c * (s - 1)
    | 2 => -c
    | _ => 0 with hL
  have hLj : IsJetA L := by
    intro k y
    have hd := (hasDerivAt_id' y).sub_const 1
    rcases k with _ | _ | _ | k
    · have h2 := ((hd.const_mul (U 1 1 - T 1 1)).const_add (U 0 1 - T 0 1)).fun_sub
        ((hd.fun_pow 2).const_mul c)
      refine h2.congr_deriv ?_
      simp only [hL]; norm_num; ring
    · refine ((hd.const_mul (2 * c)).const_sub (U 1 1 - T 1 1)).congr_deriv ?_
      simp only [hL]; norm_num
    · refine (hasDerivAt_const y (-c)).congr_deriv ?_
      simp [hL]
    · refine (hasDerivAt_const y (0 : ℝ)).congr_deriv ?_
      simp [hL]
  have h3 := pos_of_second (hj.add hLj) (m := 1) (ρ := ρ)
    (by simp only [hL]; linarith) (by simp only [hL]; linarith)
    (fun y hy => by
      have h4 : T 2 y0 + G 2 y0 ≤ T 2 y + G 2 y :=
        hmin (by constructor <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2])
      simp only [hL]; linarith) hs hs1
  have h5 := hU.sec1 s (hs.trans hρ1)
  simp only [hL] at h3
  linarith

theorem Facts.pos {org : ℕ} {secT : Bool} {T G : ℕ → ℝ → ℝ} {sl : ℝ} (hF : Facts org secT T G sl)
    (horg : org ≤ 2) {U : ℕ → ℝ → ℝ} (hU : TrueTgt org secT T sl U)
    (hnode : ∀ n : Node, ∀ k < 2, U k n.val + G k n.val = 0) (h00 : org ≠ 0 → U 0 0 + G 0 0 = 0)
    (htail : ∀ s : ℝ, 179 / 2 ≤ s → (∀ n : Node, s ≠ (n.val : ℝ)) → 0 < U 0 s + G 0 s)
    {s : ℝ} (hs : 0 < s) (hne : ∀ n : Node, s ≠ (n.val : ℝ)) : 0 < U 0 s + G 0 s := by
  have hGj := hF.jG
  set F : ℕ → ℝ → ℝ := fun k s => U k s + G k s with hFd
  have hFj : IsJetA F := hU.jet.add hGj
  rcases le_or_gt s (179 / 2) with hs2 | hs2
  swap
  · exact htail s hs2.le hne
  rcases le_or_gt s (1 / 32) with hs1 | hs1
  · -- near the origin
    have horg' : org = 0 ∨ org = 1 ∨ org = 2 := by omega
    rcases horg' with h0 | h1 | h2
    · have h := hF.origin s hs.le hs1
      change (if org = 0 then _ else _) at h
      rw [if_pos h0] at h
      linarith [hU.val s hs.le hs2]
    · have hd : ∀ y ∈ Icc (0 : ℝ) s, 0 < F 1 y := by
        intro y hy
        have h := hF.origin y hy.1 (hy.2.trans hs1)
        change (if org = 0 then _ else if org = 1 then _ else _) at h
        rw [if_neg (by omega), if_pos h1] at h
        have := hU.org1 h1 y hy.1 (hy.2.trans hs1)
        change 0 < U 1 y + G 1 y
        linarith
      have c0 : Continuous (F 0) := continuous_iff_continuousAt.mpr fun y => (hFj 0 y).continuousAt
      have mono : StrictMonoOn (F 0) (Icc 0 s) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) c0.continuousOn fun y hy => ?_
        rw [(hFj 0 y).deriv]
        have := hd y (interior_subset hy)
        simpa using this
      have h3 := mono (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
      have h4 : F 0 0 = 0 := h00 (by omega)
      rwa [h4] at h3
    · have hd : ∀ y ∈ Icc (0 : ℝ) s, 0 < G 1 y + 1000 := by
        intro y hy
        have h := hF.origin y hy.1 (hy.2.trans hs1)
        change (if org = 0 then _ else if org = 1 then _ else _) at h
        rw [if_neg (by omega), if_neg (by omega)] at h
        linarith
      have hj : ∀ y, HasDerivAt (fun y => G 0 y + 1000 * y) (G 1 y + 1000) y := by
        intro y
        have h1 := hGj 0 y
        simp only [Nat.cast_zero, zero_add, one_mul] at h1
        have h2 := (hasDerivAt_id' y).const_mul (1000 : ℝ)
        rw [mul_one] at h2
        exact h1.add h2
      have c0 : Continuous (fun y => G 0 y + 1000 * y) :=
        continuous_iff_continuousAt.mpr fun y => (hj y).continuousAt
      have mono : StrictMonoOn (fun y => G 0 y + 1000 * y) (Icc 0 s) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) c0.continuousOn fun y hy => ?_
        rw [(hj y).deriv]
        exact hd y (interior_subset hy)
      have h3 := mono (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
      dsimp only at h3
      have h4 := hU.org2 h2 s hs.le hs1
      have h5 : U 0 0 + G 0 0 = 0 := h00 (by omega)
      linarith
  · -- the cover
    rcases hF.cover s hs1.le hs2 with h | ⟨m, hm0, hmr, hsm, hcell⟩
    · change 0 < T 0 s + G 0 s at h
      linarith [hU.val s hs.le hs2]
    · set n : Node := ⟨m, hm0, hmr⟩ with hn
      have hnv : ((n.val : ℕ) : ℝ) = (m : ℝ) := rfl
      have e0 := hnode n 0 (by norm_num)
      have e1 := hnode n 1 (by norm_num)
      rw [hnv] at e0 e1
      by_cases h1 : m = 1
      · subst h1
        rw [Nat.cast_one] at e0 e1 hsm hnv
        set L : ℕ → ℝ → ℝ := fun k s => match k with
          | 0 => (U 0 1 - T 0 1) + (U 1 1 - T 1 1) * (s - 1)
          | 1 => U 1 1 - T 1 1
          | _ => 0 with hL
        have hLj : IsJetA L := by
          intro k y
          rcases k with _ | _ | k
          · have h2 := (((hasDerivAt_id' y).sub_const 1).const_mul (U 1 1 - T 1 1)).const_add
              (U 0 1 - T 0 1)
            refine h2.congr_deriv ?_
            simp [hL]
          · refine (hasDerivAt_const y (U 1 1 - T 1 1)).congr_deriv ?_
            simp [hL]
          · refine (hasDerivAt_const y (0 : ℝ)).congr_deriv ?_
            simp [hL]
        have hP : IsJetA fun k s => T k s + G k s + L k s := (hF.jT.add hGj).add hLj
        have h3 := pos_of_second hP (m := 1) (ρ := (tauRad 1 : ℝ) / 4096)
          (by simp only [hL]; linarith) (by simp only [hL]; linarith)
          (fun y hy => by
            have h4 := hcell y (by rw [Nat.cast_one]; exact hy)
            rw [if_pos rfl] at h4
            change 0 < T 2 y + G 2 y at h4
            simp only [hL]; linarith) hsm
          (fun h => hne n (h.trans (Nat.cast_one (R := ℝ)).symm))
        have h5 := hU.sec1 s (hsm.trans (le_of_eq (by unfold tauRad; norm_num)))
        simp only [hL] at h3
        change 0 < U 0 s + G 0 s
        linarith
      · refine pos_of_second hFj e0 e1 (fun y hy => ?_) hsm (hnv ▸ hne n)
        have h2 := hcell y hy
        have h3m := node_ge_three hmr hm0 h1
        have h3m' : (3 : ℝ) ≤ m := by exact_mod_cast h3m
        have hy3 : 23 / 8 ≤ y := by
          have h4 := (abs_le.mp hy).1
          have h5 : (tauRad m : ℝ) / 4096 = 1 / 8 := by
            unfold tauRad; rw [if_neg h1]; norm_num
          rw [h5] at h4
          linarith
        have h6 := hU.sec3 y hy3
        rw [if_neg h1] at h2
        change (if secT then _ else _) at h2
        change 0 < U 2 y + G 2 y
        split_ifs at h2 h6 with hsec
        · linarith
        · linarith

end LJCheck
