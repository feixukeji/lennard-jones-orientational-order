import LJ.Num.TauEndDual

/-! The solutions for all parameters `t ≥ 3714/1024` (one-parameter family of profiles). -/

open Set
open scoped Real

namespace LJCheck

open OAI.SharpPlanar (h Node X CardinalData positiveData residues)

attribute [local irreducible] mkA6 kappaR zetaR memo mkCtx mkTEnv

/-- The free data of the direct profiles for all `t`. -/
noncomputable def dirFree (t : ℝ) (i : ℕ) : ℝ := if t ≤ 8 then dD i else th 1 1 t * dD i

/-- The free data of the dual profiles for all `t`. -/
noncomputable def dualFree (t : ℝ) (i : ℕ) : ℝ := if t ≤ 10 then dE t i else dualN t * dE t i

section main

variable {qs rs : String} {Ap Am : Fv →ₗ[ℝ] Fv} {x : ℕ → X × X} (env : TauEnv qs rs Ap Am x)

include env

theorem sol_dir {t : ℝ} (ht : 3714 / 1024 ≤ t) :
    ∃ p q : CardinalData, Sol (tgJ t (dirA t) (dirB t) 0) (dirFree t) 0 1 p q := by
  by_cases h8 : t ≤ 8
  · obtain ⟨p, q, H⟩ := sol_dir_bounded env ht h8
    refine ⟨p, q, ?_⟩
    have e : dirFree t = dD := by funext i; unfold dirFree; rw [if_pos h8]
    rw [e]; exact H
  · have h8' : 8 ≤ t := (not_le.mp h8).le
    have m0 : 1 ≤ th 1 1 t := by
      have := rj_nonneg (j := 1) (by norm_num) (by linarith : 18 / 5 ≤ t)
      unfold rj at this; linarith
    have m0' : 0 < th 1 1 t := by linarith
    obtain ⟨e0, e1, e2⟩ := eps_bounds h8'
    set w := t * (rj 2 t - rj 1 t) with hw
    have a0 : 0 ≤ w / th 1 1 t := div_nonneg e0 m0'.le
    have a1 : w / th 1 1 t ≤ w := div_le_self e0 m0
    obtain ⟨p, q, H⟩ := sol_dir_end env h8' a0 (a1.trans e1)
      ((mul_le_mul_of_nonneg_left a1 (by linarith)).trans e2)
    obtain ⟨p', q', H'⟩ := H.smul m0'
    refine ⟨p', q', ?_⟩
    have e : dirFree t = fun i => th 1 1 t * dD i := by funext i; unfold dirFree; rw [if_neg h8]
    have e3 : tgJ t (dirA t) (dirB t) 0 = fun k s =>
        th 1 1 t * tgJ t (-1 + w / th 1 1 t) (-t) 0 k s := by
      funext k s
      rw [tgJ_smul]
      congr 1
      · rw [mul_add, mul_div_cancel₀ _ m0'.ne', hw]; unfold dirA dirB rj; ring
      · unfold dirB; ring
    rw [e, e3]; exact H'

theorem sol_dual {t : ℝ} (ht : 3714 / 1024 ≤ t) :
    ∃ o ≤ 2, ∃ p q : CardinalData, Sol (tgJ t (dualA t) (dualN t) 0) (dualFree t) o 0 p q := by
  by_cases h10 : t ≤ 10
  · obtain ⟨p, q, H⟩ := sol_dual_bounded env ht h10
    refine ⟨1, by norm_num, p, q, ?_⟩
    have e : dualFree t = dE t := by funext i; unfold dualFree; rw [if_pos h10]
    rw [e]; exact H
  · have h10' : 10 ≤ t := (not_le.mp h10).le
    have t0 : 0 < t := by linarith
    obtain ⟨n0, n1, n2, n3⟩ := dual_bounds (by linarith : 36269 / 10000 ≤ t)
    obtain ⟨r1, r2⟩ := dual_ratio h10'
    have hw : t⁻¹ * t = 1 := inv_mul_cancel₀ t0.ne'
    obtain ⟨p, q, H⟩ := sol_dual_end env h10' hw (div_nonneg n2 n0.le)
      ((div_le_iff₀ n0).mpr r1) (by rw [← mul_div_assoc, div_le_iff₀ n0]; exact r2)
    obtain ⟨p', q', H'⟩ := H.smul (mul_pos t0 n0)
    refine ⟨2, le_rfl, p', q', ?_⟩
    have e : dualFree t = fun i => t * dualN t * dF t⁻¹ i := by
      funext i; unfold dualFree dF dE; rw [if_neg h10]
      field_simp
    have e3 : tgJ t (dualA t) (dualN t) 0 = fun k s =>
        t * dualN t * tgJ t (t⁻¹ * (1 + dualN' t / dualN t)) t⁻¹ 0 k s := by
      funext k s
      rw [tgJ_smul]
      congr 1
      · unfold dualA; field_simp
      · field_simp
    rw [e, e3]; exact H'

end main

end LJCheck
