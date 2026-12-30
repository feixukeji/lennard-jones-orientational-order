import Order.SiteDeriv

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete

theorem site_series {η B : ℝ} (he : 0 < η) (hb : 0 ≤ B) :
    ∃ C ≥ (1:ℝ), ∀ {a : Params} {L δ : ℝ} {U : Correction}, listRadius a = B →
      Regular η L U → PlaneNorm η U δ → 0 ≤ δ → ∀ x : ℝ, η < x →
      HasSum (fun k => deriv (fun t => terms a U t k) x) (deriv (site a U) x) ∧
      ∀ k : ℕ, |deriv (fun t => terms a U t k) x| ≤ C*δ*(1/8:ℝ)^k := by
  obtain ⟨K,_,line⟩ := phi_line he hb
  refine ⟨max 1 (K*B),le_max_left _ _,?_⟩
  intro a L δ U hB reg norm hd x hx
  let F (k : ℕ) (y : ℝ) := terms a U y k
  have estimates (k : ℕ) (y : ℝ) (hy : η < y) :
      HasDerivAt (F k) (deriv (F k) y) y ∧ ‖deriv (F k) y‖ ≤ K*B*δ*(1/8:ℝ)^k := by
    obtain ⟨d,e,jet,_,bd,_⟩ := line reg norm hd k (triPoint y) (triPoint 1) (B*2^k)
      (triPoint_zero _) (triPoint_zero _) (tri_apart hy _) (by positivity)
      (fun i hi => ((offsets_iff i _).mp hi).2)
    have shifted : Line (fun t => F k (y+t)) d e := by
      refine jet.congr (.of_forall fun t => ?_)
      have tr : triPoint (y+t) = (triPoint y + t • triPoint 1 : Patch) := by
        funext i
        rw [Pi.add_apply,Pi.smul_apply,Local.triPoint_smul (y+t),add_smul,Local.triPoint_smul y]
      simp only [F,terms,hB,tr]
    have diff := (unshift_line (f := F k) (x := y) shifted).1
    refine ⟨diff.differentiableAt.hasDerivAt,?_⟩
    rw [Real.norm_eq_abs,diff.deriv]
    refine bd.trans_eq ?_
    rw [show (1/8:ℝ) = 1/16*2 by norm_num,mul_pow]
    ring
  have ha : 0 ≤ listRadius a := hB.symm ▸ hb
  obtain ⟨df,s,_⟩ := geometric_deriv (M := K*B*δ) F (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num) (fun k y hy => (estimates k y hy).1) (fun k y hy => (estimates k y hy).2)
    hx (terms_sum ha norm hd hx).1
  change HasDerivAt (site a U) (∑' k, deriv (F k) x) x at df
  rw [df.deriv]
  refine ⟨s.hasSum,fun k => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (estimates k x hx).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 (K*B)) hd) (by positivity))

end Orient.Vib.Mod
