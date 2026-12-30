import LJ.Num.Assemble
import LJCheck.Pure

/-! # The certificate for the pure power `r⁻¹²` from the outcome of the checkers -/

open Set
open scoped Real

namespace LJ

/-- The profile `s⁻⁶`, with the data `f₁ = (0, 71/10, -1/2)`, `f₂ = (41/5, 0, 1/2)`. -/
@[reducible] noncomputable def purePot : Pot where
  A := 1
  B := 0
  c₁ := 0
  d₁ := 71 / 10
  c₂ := 41 / 5
  d₂ := 0
  one_le_A := le_rfl
  A_le := by norm_num
  B_nonneg := le_rfl
  B_le := by norm_num
  data_le₁ := by rw [abs_zero, abs_of_pos (by norm_num : (0 : ℝ) < 71 / 10)]; norm_num
  data_le₂ := by rw [abs_zero, abs_of_pos (by norm_num : (0 : ℝ) < 41 / 5)]; norm_num

end LJ

namespace LJCheck

open OAI.SharpPlanar (Node X h h_pos)
open LJ (data1 data2 Hf T1 T2 sys rhs VLhat kappa tau0)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkEnv

lemma purePotOk : @PotOk LJ.purePot purePotB :=
  letI := LJ.purePot
  letI := purePotB
  { a6 := fun _ => (by simpa using RB.mem_ofInt 0 : (RB.ofInt 0).Mem (0 : ℝ))
    a12 := fun _ => (by simpa using RB.mem_ofInt 1 : (RB.ofInt 1).Mem (1 : ℝ))
    c1 := (by simpa using RB.mem_ofInt 0 : (RB.ofInt 0).Mem (0 : ℝ))
    d1 := (by simpa using RB.mem_ofFrac 71 (q := 10) (by norm_num) :
      (RB.ofFrac 71 10).Mem ((71 : ℝ) / 10))
    c2 := (by simpa using RB.mem_ofFrac 41 (q := 5) (by norm_num) :
      (RB.ofFrac 41 5).Mem ((41 : ℝ) / 5))
    d2 := (by simpa using RB.mem_ofInt 0 : (RB.ofInt 0).Mem (0 : ℝ)) }

section generic

variable [LJ.Pot] [PotB] [PotOk] {q : Quad} {r : Coef × Coef} (ok : EnvOk q r)

include ok in
/-- Soundness of `posOriginCore`: `H₂ > 0` on `[0, 1/256]`. -/
lemma posOrigin_sound (hc : posOriginCore (mkEnv q r) = true) {x1 x2 : X} (hx : Close r x1 x2)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 256)) : 0 < Hf (data2 x2) (data1 x1) y := by
  unfold posOriginCore at hc
  rw [decide_eq_true_iff] at hc
  have hcast : ((16 : ℕ) : ℝ) / 8192 = 1 / 512 := by norm_num
  have hKT : KT = 20 := rfl
  set G : ℕ → ℝ → ℝ := fun k x => HJ (data2 x2) (data1 x1) k (x - 1) with hG
  have hGj : IsJet G := by
    intro k x _
    have h1 := (hasDerivAt_HJ (data2 x2) (data1 x1) k (x - 1)).comp x
      ((hasDerivAt_id x).sub_const 1)
    exact h1.congr_deriv (by rw [hG]; dsimp only; ring)
  have hcell : CellData G (1 / 512 + 1) (1 / 512) (hJet (mkEnv q r).X (mkEnv q r).mu2 16 16 KT)
      (hErr 16 16 KT) (hRem (mkEnv q r).V2 (mkEnv q r).V1 16 16 KT) KT := by
    refine ⟨fun k hk => ?_, fun x hx' => ?_⟩
    · have h1 := mem_hJet2 ok (cn := 16) (rn := 16) (K := KT) (k := k) (by norm_num) (by norm_num)
        hk (Or.inr (by norm_num))
      have h2 := Fs_err ok (side := 1) (cn := 16) (rn := 16) (K := KT) (k := k) hk
        (by omega) hx.1 hx.2
      rw [hcast] at h1 h2
      refine ⟨_, h1, ?_⟩
      unfold Fs at h2
      rw [if_neg one_ne_zero, if_neg one_ne_zero] at h2
      have e : (HJ (data2 x2) (data1 x1) k (1 / 512) + G2J k (1 / 512)) * (1 / 512) ^ k -
          (HJ (data2 (xref r.2)) (data1 (xref r.1)) k (1 / 512) + G2J k (1 / 512)) *
            (1 / 512) ^ k =
          G k (1 / 512 + 1) * (1 / 512) ^ k -
            HJ (data2 (xref r.2)) (data1 (xref r.1)) k (1 / 512) * (1 / 512) ^ k := by
        rw [hG]; dsimp only
        rw [show (1 : ℝ) / 512 + 1 - 1 = 1 / 512 by ring]; ring
      rwa [e] at h2
    · rw [mkEnv_V1, mkEnv_V2]
      have m1 : (bigV (list2 r.2)).Mem (Vval (data2 x2) (list2 r.2).co) := by
        have h := mem_bigV (rep2 r.2)
        exact h
      have m2 : (bigV (list1 r.1)).Mem (Vval (data1 x1) (list1 r.1).co) := by
        have h := mem_bigV (rep1 r.1)
        exact h
      have hs : (0 : ℝ) ≤ x - 1 := by linarith [hx'.1]
      have h := hRem_bound m1 m2 hx.2 hx.1 (cn := 16) (rn := 16) (K' := KT) (by omega)
        le_rfl (s := x - 1) (by simpa using hs)
      rw [hcast, Hex_eq_HJ, abs_mul,
        abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 512) KT)] at h
      exact h
  have h := pos_of_lbVal hGj (by norm_num : (0 : ℝ) < 1 / 512) (by norm_num) (by decide) hcell hc
    (x := y + 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [hG] at h
  dsimp only at h
  rwa [add_sub_cancel_right, HJ_zero] at h

end generic

/-- For the pure power the dual target `T₂ = -e^{πθy} V̂_L` is nonpositive. -/
lemma pure_T2_nonpos {y : ℝ} (hy : 0 ≤ y) : @T2 LJ.purePot y ≤ 0 := by
  letI := LJ.purePot
  have h1 : 0 ≤ VLhat y := by
    unfold LJ.VLhat
    refine intervalIntegral.integral_nonneg LJ.tau0_pos.le fun τ hτ => ?_
    have hk := LJ.kappa_pos
    have h0 := hτ.1
    have e : kappa * ((1 : ℝ) * τ ^ 4 / 120 - 0 * τ) = kappa * τ ^ 4 / 120 := by ring
    change 0 ≤ kappa * ((1 : ℝ) * τ ^ 4 / 120 - 0 * τ) * _
    rw [e]
    positivity
  unfold LJ.T2
  exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le h1)

/-- Stated for variable strings, so that nothing is evaluated during elaboration. -/
lemma pureCover {qs rs : String} {side first : ℕ}
    (a : pureCells qs rs side first nodesA 120832 = true)
    (b : pureCells qs rs side 120832 nodesB 247808 = true)
    (c : pureCells qs rs side 247808 nodesC 366592 = true) : @Cover purePotB qs rs side first := by
  unfold pureCells at a b c
  exact @Cover.mk purePotB qs rs side first a b c

/-- The `(12,6)` checks `hblock` may be reused: the interpolation operator does not depend on the
potential. -/
theorem pureCertificate_of_checks (qs rs inv : String)
    (hquad : checkQuad qs = true) (hblock : checkBlock qs inv = true)
    (hres : pureRes qs rs = true) (horigin : pureOrigin qs rs = true)
    (hP : pureP qs = true) (htail : pureTail rs = true)
    (h0 : @Cover purePotB qs rs 0 512) (h1 : @Cover purePotB qs rs 1 16) :
    @LJ.Certificate LJ.purePot := by
  obtain ⟨Ap, Am, hA⟩ := blockOk_of_check qs inv hquad hblock
  letI := LJ.purePot
  letI := purePotB
  haveI := purePotOk
  unfold pureOrigin at horigin
  dsimp only at horigin
  simp only [Bool.and_eq_true] at horigin
  have ok := envOk_of_check qs rs hquad horigin.1.1 horigin.1.2
  exact certificate_core qs rs hA hquad hres hP htail h0 h1 fun x1 x2 hx _ y hy hy1 =>
    (pure_T2_nonpos hy.le).trans_lt (posOrigin_sound ok horigin.2 hx ⟨hy.le, hy1⟩)

end LJCheck
