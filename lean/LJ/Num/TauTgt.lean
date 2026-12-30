import LJ.Num.TauTM

/-! Soundness of the jets of the targets `e^{πθs - t(s-1)} (A + B(s-1) + C(s-1)²)`. -/

open scoped Real

namespace LJCheck

open OAI.SharpPlanar (h)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx

/-- `F k` are the scaled derivatives `F⁽ᵏ⁾/k!` of `F 0` on the whole line. -/
def IsJetA (F : ℕ → ℝ → ℝ) : Prop := ∀ k x, HasDerivAt (F k) ((k + 1) * F (k + 1) x) x

/-- Scaled derivatives of `e^{πθs - t(s-1)}`. -/
noncomputable def eJ (t : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (π * h - t) ^ k / (k.factorial : ℝ) * Real.exp (π * h * s - t * (s - 1))

/-- Scaled derivatives of the target. -/
noncomputable def tgJ (t A B C : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  eJ t k s * (A + (s - 1) * B + (s - 1) * (s - 1) * C) +
    (if k = 0 then 0 else eJ t (k - 1) s * (B + 2 * (s - 1) * C)) +
    (if k ≤ 1 then 0 else eJ t (k - 2) s * C)

lemma isJet_eJ (t : ℝ) : IsJetA (eJ t) := by
  intro k s
  have h1 : HasDerivAt (fun s : ℝ => π * h * s - t * (s - 1)) (π * h - t) s := by
    have h2 := ((hasDerivAt_id s).const_mul (π * h)).fun_sub
      (((hasDerivAt_id s).sub_const 1).const_mul t)
    simpa using h2
  have h3 := (h1.exp).const_mul ((π * h - t) ^ k / (k.factorial : ℝ))
  refine h3.congr_deriv ?_
  unfold eJ
  have h4 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have h5 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma isJet_tgJ (t A B C : ℝ) : IsJetA (tgJ t A B C) := by
  intro k s
  have hq0 : HasDerivAt (fun s : ℝ => A + (s - 1) * B + (s - 1) * (s - 1) * C)
      (B + 2 * (s - 1) * C) s := by
    have h1 := (hasDerivAt_id s).sub_const 1
    have h2 := (((h1.mul_const B).const_add A)).add ((h1.mul h1).mul_const C)
    refine h2.congr_deriv ?_
    simp only [id]; ring
  have hq1 : HasDerivAt (fun s : ℝ => B + 2 * (s - 1) * C) (2 * C) s := by
    have h1 := (((hasDerivAt_id s).sub_const 1).const_mul 2).mul_const C
    refine (h1.const_add B).congr_deriv ?_
    ring
  have e0 := (isJet_eJ t k s).mul hq0
  rcases k with _ | _ | k
  · have hf : (fun s => tgJ t A B C 0 s) =
        fun s => eJ t 0 s * (A + (s - 1) * B + (s - 1) * (s - 1) * C) := by
      funext x; simp [tgJ]
    change HasDerivAt (fun s => tgJ t A B C 0 s) _ s
    rw [hf]
    refine e0.congr_deriv ?_
    simp [tgJ]
  · have e1 := (isJet_eJ t 0 s).mul hq1
    have hf : (fun s => tgJ t A B C (0 + 1) s) =
        fun s => eJ t (0 + 1) s * (A + (s - 1) * B + (s - 1) * (s - 1) * C) +
          eJ t 0 s * (B + 2 * (s - 1) * C) := by
      funext x; simp [tgJ]
    change HasDerivAt (fun s => tgJ t A B C (0 + 1) s) _ s
    rw [hf]
    refine (e0.add e1).congr_deriv ?_
    simp only [tgJ]
    norm_num
    ring
  · have e1 := (isJet_eJ t (k + 1) s).mul hq1
    have e2 := (isJet_eJ t k s).mul_const C
    have hf : (fun s => tgJ t A B C (k + 1 + 1) s) =
        fun s => eJ t (k + 1 + 1) s * (A + (s - 1) * B + (s - 1) * (s - 1) * C) +
          eJ t (k + 1) s * (B + 2 * (s - 1) * C) + eJ t k s * C := by
      funext x
      simp only [tgJ]
      rw [if_neg (by omega), if_neg (by omega)]
      rfl
    change HasDerivAt (fun s => tgJ t A B C (k + 1 + 1) s) _ s
    rw [hf]
    refine ((e0.add e1).add e2).congr_deriv ?_
    simp only [tgJ]
    rw [if_neg (by omega), if_neg (by omega)]
    have i1 : k + 1 + 1 + 1 - 1 = k + 1 + 1 := by omega
    have i2 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
    rw [i1, i2]
    push_cast
    ring

lemma tgJ_zero (t A B C s : ℝ) : tgJ t A B C 0 s =
    Real.exp (π * h * s - t * (s - 1)) * (A + (s - 1) * B + (s - 1) * (s - 1) * C) := by
  simp [tgJ, eJ]

lemma mem_pthT : pthR.Mem (π * h) := RB.mem_mul mem_piR mem_thetaR

lemma mem_xRB (cn : ℕ) : (xRB cn).Mem ((cn : ℝ) / 8192 - 1) := by
  have h1 := RB.mem_ofFrac ((cn : ℤ) - 8192) (q := 8192) (by norm_num)
  unfold xRB
  convert h1 using 1
  push_cast; ring

/-- The parameters of `T` at `z` are `t, A, B, C`. -/
structure TgtAt (T : Tgt) (z t A B C : ℝ) : Prop where
  t : ∃ a b : ℝ, T.tm.Mem a ∧ T.tr.Mem b ∧ t = a + b * z
  A : T.A.Mem z A
  B : T.B.Mem z B
  C : T.C.Mem z C

section tgt

variable {T : Tgt} {z t A B C : ℝ} (hz : |z| ≤ 1) (hT : TgtAt T z t A B C)

include hz hT

lemma mem_expAffT (cn : ℕ) :
    (TM.expAff (pthR * RB.ofFrac (cn : ℤ) 8192 - T.tm * xRB cn) (-(T.tr * xRB cn))).Mem z
      (Real.exp (π * h * ((cn : ℝ) / 8192) - t * ((cn : ℝ) / 8192 - 1))) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hT.t
  have hc := mem_frac8192 cn
  have hx := mem_xRB cn
  have h1 := TM.mem_expAff hz (RB.mem_sub (RB.mem_mul mem_pthT hc) (RB.mem_mul ha hx))
    (RB.mem_neg (RB.mem_mul hb hx))
  convert h1 using 2
  ring

lemma mem_stepT (rn : ℕ) :
    (TM.aff ((pthR - T.tm) * RB.ofFrac (rn : ℤ) 8192)
      (-(T.tr * RB.ofFrac (rn : ℤ) 8192))).Mem z ((π * h - t) * ((rn : ℝ) / 8192)) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hT.t
  have hr := mem_frac8192 rn
  have h1 := TM.mem_aff (z := z) (RB.mem_mul (RB.mem_sub mem_pthT ha) hr)
    (RB.mem_neg (RB.mem_mul hb hr))
  convert h1 using 1
  ring

lemma mem_expJetT {cn rn K k : ℕ} (hk : k < K) :
    (aget (expJetT T cn rn K) k).Mem z
      (eJ t k ((cn : ℝ) / 8192) * ((rn : ℝ) / 8192) ^ k) := by
  unfold expJetT
  dsimp only
  have hk' : k ≤ K - 1 := by omega
  rw [aget_iterArr _ _ hk']
  clear hk hk'
  induction k with
  | zero =>
    have h1 := mem_expAffT hz hT cn
    simpa [iterFn, eJ] using h1
  | succ k ih =>
    rw [iterFn]
    have h1 := TM.mem_divNat (k := k + 1) (Nat.succ_pos k)
      (TM.mem_mul hz ih (mem_stepT hz hT rn))
    convert h1 using 1
    unfold eJ
    have h4 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have h5 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    field_simp

lemma mem_tgtJet {cn rn K k : ℕ} (hk : k < K) :
    (aget (tgtJet T cn rn K) k).Mem z
      (tgJ t A B C k ((cn : ℝ) / 8192) * ((rn : ℝ) / 8192) ^ k) := by
  have hr := mem_frac8192 rn
  have hx := mem_xRB cn
  have q0 := TM.mem_add (TM.mem_add hT.A (TM.mem_smul hx hT.B))
    (TM.mem_smul (RB.mem_mul hx hx) hT.C)
  have q1 := TM.mem_smul hr (TM.mem_add hT.B (TM.mem_smul (RB.mem_mulInt 2 hx) hT.C))
  have q2 := TM.mem_smul (RB.mem_mul hr hr) hT.C
  have e2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [e2] at q1
  unfold tgtJet
  dsimp only
  rw [aget_memo _ hk]
  rcases k with _ | _ | k
  · rw [if_pos rfl]
    have h1 := TM.mem_mul hz (mem_expJetT hz hT (cn := cn) (rn := rn) hk) q0
    convert h1 using 1
    simp [tgJ]
  · rw [if_neg (by omega), if_pos rfl]
    have h1 := TM.mem_add
      (TM.mem_mul hz (mem_expJetT hz hT (cn := cn) (rn := rn) (k := 0 + 1) hk) q0)
      (TM.mem_mul hz (mem_expJetT hz hT (cn := cn) (rn := rn) (K := K) (k := 0) (by omega)) q1)
    convert h1 using 1
    simp only [tgJ]
    norm_num
    ring
  · rw [if_neg (by omega), if_neg (by omega)]
    have i1 : k + 1 + 1 - 1 = k + 1 := by omega
    have i2 : k + 1 + 1 - 2 = k := by omega
    rw [i1, i2]
    have h1 := TM.mem_add (TM.mem_add
      (TM.mem_mul hz (mem_expJetT hz hT (cn := cn) (rn := rn) (k := k + 1 + 1) hk) q0)
      (TM.mem_mul hz (mem_expJetT hz hT (cn := cn) (rn := rn) (K := K) (k := k + 1) (by omega)) q1))
      (TM.mem_mul hz (mem_expJetT hz hT (cn := cn) (rn := rn) (K := K) (k := k) (by omega)) q2)
    convert h1 using 1
    simp only [tgJ]
    rw [if_neg (by omega), if_neg (by omega), i1, i2]
    ring

/-- The remainder bound of the target. -/
lemma tgtRem_bound {cn rn K : ℕ} (hK2 : 2 ≤ K) (hK : K ≤ 23) :
    ∃ b : ℝ, (tgtRem T cn rn K).Mem b ∧ ∀ s : ℝ, |s - (cn : ℝ) / 8192| ≤ (rn : ℝ) / 8192 →
      |tgJ t A B C K s| * ((rn : ℝ) / 8192) ^ K ≤ b := by
  set c : ℝ := (cn : ℝ) / 8192 with hc
  set ρ : ℝ := (rn : ℝ) / 8192 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hr : (RB.ofFrac (rn : ℤ) 8192).Mem ρ := mem_frac8192 rn
  have hx := mem_absB (mem_xRB cn)
  rw [← hc] at hx
  have hE0 := mem_absB (TM.mem_coll hz (mem_expAffT hz hT cn))
  have hg := mem_absB (TM.mem_coll hz (mem_stepT hz hT rn))
  rw [← hc] at hE0
  rw [← hρ] at hg
  set e0 : ℝ := |Real.exp (π * h * c - t * (c - 1))| with he0
  set g : ℝ := |(π * h - t) * ρ| with hgdef
  have hy := RB.mem_add hx hr
  set y : ℝ := |c - 1| + ρ with hydef
  have mA := mem_absB (TM.mem_coll hz hT.A)
  have mB := mem_absB (TM.mem_coll hz hT.B)
  have mC := mem_absB (TM.mem_coll hz hT.C)
  have hEg := RB.mem_mul hE0 (mem_rbexp hg)
  have m0 := mem_expSeq hEg hg (j := K) hK
  have m1 := mem_expSeq hEg hg (j := K - 1) (by omega)
  have m2 := mem_expSeq hEg hg (j := K - 2) (by omega)
  have hmem := RB.mem_add (RB.mem_add
    (RB.mem_mul m0 (RB.mem_add (RB.mem_add mA (RB.mem_mul mB hy)) (RB.mem_mul mC (RB.mem_mul hy hy))))
    (RB.mem_mul m1 (RB.mem_mul hr (RB.mem_add mB (RB.mem_mul mC (RB.mem_mulInt 2 hy))))))
    (RB.mem_mul m2 (RB.mem_mul (RB.mem_mul hr hr) mC))
  refine ⟨_, hmem, fun s hs => ?_⟩
  have g0 : 0 ≤ g := abs_nonneg _
  have y0 : 0 ≤ y := by positivity
  have e00 : 0 ≤ e0 := abs_nonneg _
  have hs1 : |s - 1| ≤ y := by
    have e : s - 1 = (c - 1) + (s - c) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add le_rfl hs)
  have hexp : Real.exp (π * h * s - t * (s - 1)) ≤ e0 * Real.exp g := by
    have e : π * h * s - t * (s - 1) = (π * h * c - t * (c - 1)) + (π * h - t) * (s - c) := by ring
    rw [e, Real.exp_add, he0, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hgdef, abs_mul, abs_of_nonneg hρ0]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have hE : ∀ k : ℕ, |eJ t k s| * ρ ^ k ≤ e0 * Real.exp g * g ^ k / (k.factorial : ℝ) := by
    intro k
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    unfold eJ
    rw [abs_mul, abs_div, abs_pow, abs_of_pos hf, abs_of_pos (Real.exp_pos _)]
    have e : g ^ k = |π * h - t| ^ k * ρ ^ k := by
      rw [hgdef, abs_mul, abs_of_nonneg hρ0, mul_pow]
    rw [e]
    have := mul_le_mul_of_nonneg_left hexp
      (show 0 ≤ |π * h - t| ^ k * ρ ^ k / (k.factorial : ℝ) by positivity)
    calc |π * h - t| ^ k / (k.factorial : ℝ) * Real.exp (π * h * s - t * (s - 1)) * ρ ^ k =
          |π * h - t| ^ k * ρ ^ k / (k.factorial : ℝ) *
            Real.exp (π * h * s - t * (s - 1)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hG0 : ∀ k : ℕ, 0 ≤ e0 * Real.exp g * g ^ k / (k.factorial : ℝ) := fun k => by positivity
  have q0 : |A + (s - 1) * B + (s - 1) * (s - 1) * C| ≤ |A| + |B| * y + |C| * (y * y) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
    · rw [abs_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hs1 hs1 (abs_nonneg _) y0) (abs_nonneg _)
  have q1 : |B + 2 * (s - 1) * C| ≤ |B| + |C| * (((2 : ℤ) : ℝ) * y) := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_mul, mul_comm, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    push_cast
    exact mul_le_mul_of_nonneg_left hs1 (by norm_num)
  have i1 : K = (K - 1) + 1 := by omega
  have i2 : K = (K - 2) + 2 := by omega
  have p1 : ρ ^ K = ρ ^ (K - 1) * ρ := by conv_lhs => rw [i1, pow_succ]
  have p2 : ρ ^ K = ρ ^ (K - 2) * (ρ * ρ) := by conv_lhs => rw [i2, pow_add, pow_two]
  unfold tgJ
  rw [if_neg (by omega), if_neg (by omega)]
  have a0 := mul_le_mul (hE K) q0 (abs_nonneg _) (hG0 K)
  have a1 := mul_le_mul (hE (K - 1)) (mul_le_mul_of_nonneg_left q1 hρ0)
    (mul_nonneg hρ0 (abs_nonneg _)) (hG0 (K - 1))
  have a2 := mul_le_mul_of_nonneg_right (hE (K - 2))
    (show 0 ≤ ρ * ρ * |C| by positivity)
  have ht := mul_le_mul_of_nonneg_right ((abs_add_le
    (eJ t K s * (A + (s - 1) * B + (s - 1) * (s - 1) * C) + eJ t (K - 1) s * (B + 2 * (s - 1) * C))
    (eJ t (K - 2) s * C)).trans (add_le_add (abs_add_le _ _) le_rfl)) (pow_nonneg hρ0 K)
  refine ht.trans ?_
  rw [add_mul, add_mul, abs_mul, abs_mul, abs_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine le_trans (le_of_eq ?_) a0; ring
  · refine le_trans (le_of_eq ?_) a1; rw [p1]; ring
  · refine le_trans (le_of_eq ?_) a2; rw [p2]; ring

end tgt

end LJCheck
