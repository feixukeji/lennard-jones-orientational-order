import LJ.Num.TauBounds
import LJ.Num.TauSol

/-! The bounded pieces of the parameter range (one-parameter family of profiles). -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (h Node X CardinalData positiveData residues)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

/-! ### Scaling -/

lemma tgJ_smul (c t A B : ℝ) (k : ℕ) (s : ℝ) :
    c * tgJ t A B 0 k s = tgJ t (c * A) (c * B) 0 k s := by
  unfold tgJ; split_ifs <;> ring

lemma Sol.smul {U : ℕ → ℝ → ℝ} {d : ℕ → ℝ} {o1 o2 : ℕ} {p q : CardinalData}
    (H : Sol U d o1 o2 p q) {c : ℝ} (hc : 0 < c) :
    ∃ p' q', Sol (fun k s => c * U k s) (fun i => c * d i) o1 o2 p' q' := by
  have e : ∀ (p q : CardinalData) k s, HJ (lcd c p (positiveData 0)) (lcd c q (positiveData 0)) k s =
      c * HJ p q k s := fun p q k s => by rw [HJ_lcd, HJ_pos_zero, add_zero]
  obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := H.extra
  refine ⟨lcd c p (positiveData 0), lcd c q (positiveData 0), ?_, ?_, ?_, ?_, ?_, fun h0 => ?_,
    fun h0 => ?_, ?_⟩
  · simp only [lcd, positiveData, add_zero, a0, a1, a2, b0, b1, b2, and_self]
  · intro n k hk; rw [e, H.node1 n k hk]
  · intro n k hk; rw [e, H.node2 n k hk, mul_zero]
  · intro h0 s hs hne
    rw [e]
    refine mul_lt_mul_of_pos_left (H.pos1 (fun h => ?_) s hs hne) hc
    have := h0 h
    rw [e] at this
    exact mul_left_cancel₀ hc.ne' this
  · intro h0 s hs hne
    rw [e]
    refine mul_pos hc (H.pos2 (fun h => ?_) s hs hne)
    have := h0 h
    rw [e] at this
    exact (mul_eq_zero.mp this).resolve_left hc.ne'
  · rw [e]; exact mul_lt_mul_of_pos_left (H.zero1 h0) hc
  · rw [e]; exact mul_pos hc (H.zero2 h0)
  · obtain ⟨c', ρ, hc', hρ, h⟩ := H.quad1
    refine ⟨c * c', ρ, mul_pos hc hc', hρ, fun s hs => ?_⟩
    rw [e, ← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h s hs) hc.le

/-! ### The second derivative far out -/

lemma tgJ_far {t A B : ℝ} (ht : 36269 / 10000 ≤ t) (hA : |A| ≤ 11 / 10) (hB : |B| ≤ 1003 / 1000 * t)
    {s : ℝ} (hs : 179 / 2 ≤ s) : |2 * tgJ t A B 0 2 s| ≤ 1 / 1000 := by
  obtain ⟨ha1, ha2⟩ := pi_h_bounds
  rw [tgJ_two]
  set a := π * h with ha
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, s = x + 1 := ⟨s - 1, by ring⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, t = c + a := ⟨t - a, by ring⟩
  have hx : 177 / 2 ≤ x := by linarith
  have hc : 237 / 100 ≤ c := by linarith
  have e : a * (x + 1) - (c + a) * (x + 1 - 1) = a - c * x := by ring
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hq : |A + (x + 1 - 1) * B| ≤ 11 / 10 + x * (1003 / 1000 * (c + a)) := by
    refine (abs_add_le _ _).trans (add_le_add hA ?_)
    rw [abs_mul, add_sub_cancel_right, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hB (by linarith)
  set w := c * x with hw
  have hw1 : 200 ≤ w := by rw [hw]; nlinarith
  have hcw : c ≤ w := by rw [hw]; nlinarith
  have hca : c + a ≤ 154 / 100 * c := by linarith
  have h2 : |(a - (c + a)) ^ 2 * (A + (x + 1 - 1) * B) + 2 * (a - (c + a)) * B| ≤ 6 * w ^ 3 := by
    have e1 : a - (c + a) = -c := by ring
    rw [e1]
    have h3 : |(-c) ^ 2 * (A + (x + 1 - 1) * B)| ≤
        c ^ 2 * (11 / 10 + x * (1003 / 1000 * (c + a))) := by
      rw [abs_mul, abs_of_nonneg (by positivity), neg_pow_two]
      exact mul_le_mul_of_nonneg_left hq (by positivity)
    have h4 : |2 * -c * B| ≤ 2 * c * (1003 / 1000 * (c + a)) := by
      rw [abs_mul, mul_neg, abs_neg, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hB (by linarith)
    refine (abs_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
    have h5 : c ^ 2 * (x * (1003 / 1000 * (c + a))) ≤ 155 / 100 * (c ^ 2 * w) := by
      have : x * (1003 / 1000 * (c + a)) ≤ 155 / 100 * w := by
        rw [hw]; nlinarith
      nlinarith [sq_nonneg c]
    have h6 : c ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by linarith) hcw 2
    have h7 : c * (c + a) ≤ 154 / 100 * w ^ 2 := by nlinarith
    have h8 : w ^ 2 * w = w ^ 3 := by ring
    have h9 : c ^ 2 * w ≤ w ^ 3 := by nlinarith
    nlinarith
  have h10 : Real.exp (a - w) * w ^ 3 ≤ 1 / 10 ^ 4 := by
    have b1 : w / 6 + 1 ≤ Real.exp (w / 6) := Real.add_one_le_exp _
    have b2 : w ^ 3 ≤ 216 * Real.exp (w / 2) := by
      have b3 : Real.exp (w / 2) = Real.exp (w / 6) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have b4 := pow_le_pow_left₀ (by linarith : 0 ≤ w / 6) (by linarith : w / 6 ≤ Real.exp (w / 6)) 3
      rw [b3]; nlinarith
    have b5 : Real.exp (a - w) * Real.exp (w / 2) ≤ Real.exp (-((98 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
    have b6 : Real.exp (-((98 : ℕ) : ℝ)) ≤ 1 / 10 ^ 7 :=
      (exp_neg_nat 98).trans (by
        rw [one_div]
        exact inv_anti₀ (by norm_num) (le_trans (by norm_num : (10 : ℝ) ^ 7 ≤ 2 ^ 98)
          (pow_le_pow_left₀ (by norm_num) (by norm_num) 98)))
    have b7 := mul_le_mul_of_nonneg_left b2 (Real.exp_pos (a - w)).le
    nlinarith
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
  linarith

/-! ### Single pieces -/

theorem sol_single {qs rs : String} {Ap Am : Fv →ₗ[ℝ] Fv} {x : ℕ → X × X}
    (env : TauEnv qs rs Ap Am x) {z : ℝ} (hz : |z| ≤ 1) {P : PairInst} {org1 org2 : ℕ} {secT : Bool}
    (hP : P.Ok z org1 org2 secT) (ho1 : org1 ≤ 2) (ho2 : org2 ≤ 1) {U : ℕ → ℝ → ℝ}
    (hU : TrueTgt org1 secT (tgJ P.t P.A P.B P.C) P.sl U)
    (hfar : ∀ s : ℝ, 179 / 2 ≤ s → |2 * U 2 s| ≤ 1 / 1000) (hb : FarBound U)
    (hv : ∀ i < 12, P.v' i = U (i % 2) (tauNode (i / 2))) :
    ∃ p q : CardinalData, Sol U P.d' org1 org2 p q := by
  have h := sol_of_rows env hz hP hP ho1 ho2 zero_le_one (le_refl (0 : ℝ)) (add_zero 1) (U := U)
    (by simpa using hU) hfar hb (by simpa using hv)
  simpa using h

/-- The solution for a target without error. -/
theorem sol_exact {qs rs : String} {Ap Am : Fv →ₗ[ℝ] Fv} {x : ℕ → X × X}
    (env : TauEnv qs rs Ap Am x) {z : ℝ} (hz : |z| ≤ 1) {T : Tgt} {d : Array TM} {org1 org2 : ℕ}
    {t A B : ℝ} {d' : ℕ → ℝ} (hP : (⟨T, d, nodeVals T, RB.zero, t, A, B, 0, 0, d',
      nodeV t A B 0⟩ : PairInst).Ok z org1 org2 true) (ho1 : org1 ≤ 1) (ho2 : org2 ≤ 1)
    (ht : 36269 / 10000 ≤ t) (hA : |A| ≤ 11 / 10) (hB : |B| ≤ 1003 / 1000 * t) :
    ∃ p q : CardinalData, Sol (tgJ t A B 0) d' org1 org2 p q :=
  sol_single env hz hP (ho1.trans (by norm_num)) ho2 (trueTgt_self (isJet_tgJ _ _ _ _) (by omega))
    (fun _ hs => tgJ_far ht hA hB hs) (farBound_tgJ ht hA hB) (fun _ _ => rfl)

lemma cover_unit {t : ℝ} {tn rn : ℕ} (hr : 0 < rn) (h1 : ((tn : ℝ) - rn) / 1024 ≤ t)
    (h2 : t ≤ ((tn : ℝ) + rn) / 1024) :
    ∃ z : ℝ, |z| ≤ 1 ∧ t = (((tn : ℤ) : ℝ) / 1024) + (((rn : ℤ) : ℝ) / 1024) * z := by
  have hr' : (0 : ℝ) < rn := by exact_mod_cast hr
  refine ⟨(1024 * t - tn) / rn, ?_, ?_⟩
  · rw [abs_le, le_div_iff₀ hr', div_le_iff₀ hr']
    constructor <;> linarith
  · push_cast; field_simp; ring

lemma piecesDir_cover {t : ℝ} (h1 : 3714 / 1024 ≤ t) (h2 : t ≤ 8) :
    ∃ p ∈ piecesDir, 0 < p.2 ∧ ((p.1 : ℝ) - p.2) / 1024 ≤ t ∧ t ≤ ((p.1 : ℝ) + p.2) / 1024 := by
  have go : ∀ a b : ℕ, (a, b) ∈ piecesDir → 0 < b → ((a : ℝ) - b) / 1024 ≤ t →
      t ≤ ((a : ℝ) + b) / 1024 →
      ∃ p ∈ piecesDir, 0 < p.2 ∧ ((p.1 : ℝ) - p.2) / 1024 ≤ t ∧ t ≤ ((p.1 : ℝ) + p.2) / 1024 :=
    fun a b h c d e => ⟨(a, b), h, c, d, e⟩
  rcases le_total t (4102 / 1024) with h | a1
  · exact go 3908 194 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (4542 / 1024) with h | a2
  · exact go 4322 220 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (5042 / 1024) with h | a3
  · exact go 4792 250 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (5604 / 1024) with h | a4
  · exact go 5323 281 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (6176 / 1024) with h | a5
  · exact go 5890 286 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (6748 / 1024) with h | a6
  · exact go 6462 286 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (7320 / 1024) with h | a7
  · exact go 7034 286 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (7892 / 1024) with h | a8
  · exact go 7606 286 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · exact go 8178 286 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

lemma piecesDual_cover {t : ℝ} (h1 : 3714 / 1024 ≤ t) (h2 : t ≤ 10) :
    ∃ p ∈ piecesDual, 0 < p.2 ∧ ((p.1 : ℝ) - p.2) / 1024 ≤ t ∧ t ≤ ((p.1 : ℝ) + p.2) / 1024 := by
  have go : ∀ a b : ℕ, (a, b) ∈ piecesDual → 0 < b → ((a : ℝ) - b) / 1024 ≤ t →
      t ≤ ((a : ℝ) + b) / 1024 →
      ∃ p ∈ piecesDual, 0 < p.2 ∧ ((p.1 : ℝ) - p.2) / 1024 ≤ t ∧ t ≤ ((p.1 : ℝ) + p.2) / 1024 :=
    fun a b h c d e => ⟨(a, b), h, c, d, e⟩
  rcases le_total t (3808 / 1024) with h | a1
  · exact go 3761 47 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (4010 / 1024) with h | a2
  · exact go 3909 101 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (4242 / 1024) with h | a3
  · exact go 4126 116 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (4504 / 1024) with h | a4
  · exact go 4373 131 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (4804 / 1024) with h | a5
  · exact go 4654 150 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (5144 / 1024) with h | a6
  · exact go 4974 170 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (5536 / 1024) with h | a7
  · exact go 5340 196 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (5978 / 1024) with h | a8
  · exact go 5757 221 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (6478 / 1024) with h | a9
  · exact go 6228 250 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (7052 / 1024) with h | a10
  · exact go 6765 287 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (7696 / 1024) with h | a11
  · exact go 7374 322 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (8384 / 1024) with h | a12
  · exact go 8040 344 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (9120 / 1024) with h | a13
  · exact go 8752 368 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total t (9898 / 1024) with h | a14
  · exact go 9509 389 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · exact go 10307 409 (by decide) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

lemma mem_mic (k : ℤ) : (mic k).Mem ((k : ℝ) / 1000000) := by
  have := RB.mem_ofFrac k (q := 1000000) (by norm_num)
  unfold mic
  exact_mod_cast this

lemma mem_f1024 (n : ℕ) : (RB.ofFrac (n : ℤ) 1024).Mem (((n : ℤ) : ℝ) / 1024) := by
  have := RB.mem_ofFrac (n : ℤ) (q := 1024) (by norm_num)
  exact_mod_cast this

lemma dual_sum_le {t : ℝ} (ht : 36269 / 10000 ≤ t) : dualN t + dualN' t ≤ 1 := by
  obtain ⟨z0, z1, z2⟩ := rj_small ht (j := 0) (by norm_num)
  obtain ⟨a0, a1, a2⟩ := rj_small ht (j := 1) (by norm_num)
  obtain ⟨b0, b1, b2⟩ := rj_small ht (j := 2) le_rfl
  have d1 := mul_nonneg (by linarith : 0 ≤ t) a0
  have e : dualN t + dualN' t =
      1 - 6 * Real.exp (-t) * (1 + t * rj 1 t - t * rj 2 t - rj 0 t + 2 * rj 1 t) := by
    unfold dualN dualN'; rw [th_zero_eq, th_zero_eq, th_zero_eq]; unfold rj; ring
  rw [e]
  have : 0 ≤ 6 * Real.exp (-t) * (1 + t * rj 1 t - t * rj 2 t - rj 0 t + 2 * rj 1 t) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- The free data of the direct profiles. -/
noncomputable def dD (i : ℕ) : ℝ := (dirD i : ℝ) / 1000000

/-- The free data of the dual profiles. -/
noncomputable def dE (t : ℝ) (i : ℕ) : ℝ :=
  (dualD0 i : ℝ) / 1000000 * t + (dualD1 i : ℝ) / 1000000

theorem sol_dir_bounded {qs rs : String} {Ap Am : Fv →ₗ[ℝ] Fv} {x : ℕ → X × X}
    (env : TauEnv qs rs Ap Am x) {t : ℝ} (h1 : 3714 / 1024 ≤ t) (h2 : t ≤ 8) :
    ∃ p q : CardinalData, Sol (tgJ t (dirA t) (dirB t) 0) dD 0 1 p q := by
  obtain ⟨⟨tn, rn⟩, hp, hr, a1, a2⟩ := piecesDir_cover h1 h2
  obtain ⟨z, hz, hzt⟩ := cover_unit hr a1 a2
  have ht : 36269 / 10000 ≤ t := by linarith
  obtain ⟨bA, bB⟩ := dir_bounds ht
  have hT := mem_dirTgt hz (mem_f1024 tn) (mem_f1024 rn) hzt (by linarith)
  have hmem : ∀ R ∈ dirPiece tn rn, R ∈ allRows := fun R hR => by
    unfold allRows
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_flatMap.mpr ⟨(tn, rn), hp, hR⟩))))
  refine sol_exact env hz (T := dirTgt (RB.ofFrac (tn : ℤ) 1024) (RB.ofFrac (rn : ℤ) 1024))
    (d := memo 6 (fun j => TM.const (mic (dirD j)))) ⟨hmem _ ?_, hmem _ ?_, hT, fun j hj => ?_,
      fun i hi => mem_nodeVals hz hT hi, RB.mem_zero⟩ (by norm_num) le_rfl ht bA bB
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [aget_memo _ hj]; exact TM.mem_const (mem_mic _)

theorem sol_dual_bounded {qs rs : String} {Ap Am : Fv →ₗ[ℝ] Fv} {x : ℕ → X × X}
    (env : TauEnv qs rs Ap Am x) {t : ℝ} (h1 : 3714 / 1024 ≤ t) (h2 : t ≤ 10) :
    ∃ p q : CardinalData, Sol (tgJ t (dualA t) (dualN t) 0) (dE t) 1 0 p q := by
  obtain ⟨⟨tn, rn⟩, hp, hr, a1, a2⟩ := piecesDual_cover h1 h2
  obtain ⟨z, hz, hzt⟩ := cover_unit hr a1 a2
  have ht : 36269 / 10000 ≤ t := by linarith
  obtain ⟨b1, b2, b3, b4⟩ := dual_bounds ht
  have hT := mem_dualTgt hz (mem_f1024 tn) (mem_f1024 rn) hzt (by linarith)
  have hmem : ∀ R ∈ dualPiece tn rn, R ∈ allRows := fun R hR => by
    unfold allRows
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨(tn, rn), hp, hR⟩)))
  refine sol_exact env hz (T := dualTgt (RB.ofFrac (tn : ℤ) 1024) (RB.ofFrac (rn : ℤ) 1024))
    (d := memo 6 (fun j => TM.aff (mic (dualD0 j) * RB.ofFrac (tn : ℤ) 1024 + mic (dualD1 j))
      (mic (dualD0 j) * RB.ofFrac (rn : ℤ) 1024))) ⟨hmem _ ?_, hmem _ ?_, hT, fun j hj => ?_,
      fun i hi => mem_nodeVals hz hT hi, RB.mem_zero⟩ le_rfl (by norm_num) ht ?_ ?_
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [aget_memo _ hj]
    have h3 := TM.mem_aff (z := z) (RB.mem_add (RB.mem_mul (mem_mic (dualD0 j)) (mem_f1024 tn))
      (mem_mic (dualD1 j))) (RB.mem_mul (mem_mic (dualD0 j)) (mem_f1024 rn))
    have e : dE t j = (dualD0 j : ℝ) / 1000000 * (((tn : ℤ) : ℝ) / 1024) +
        (dualD1 j : ℝ) / 1000000 + (dualD0 j : ℝ) / 1000000 * (((rn : ℤ) : ℝ) / 1024) * z := by
      unfold dE; rw [hzt]; ring
    change TM.Mem _ z (dE t j)
    rw [e]; exact h3
  · have := dual_sum_le ht
    unfold dualA; rw [abs_le]
    constructor <;> linarith
  · rw [abs_of_pos b1]; linarith

end LJCheck
