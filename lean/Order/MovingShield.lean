import Order.MovingCap
import Order.ShieldGrowth

noncomputable section
open LJ Real Filter Topology Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

theorem moving_shield_line {η τ : ℝ} (he : 0 < η) (ht : 0 < τ) :
    ∃ (K : ℝ) (m : ℕ), 1 ≤ K ∧
      ∀ {a : Params} {l : ℝ}, Margin a l → a.η = η → a.pairTol = τ → 1 ≤ a.β →
      ∀ (V : Finset Lattice) (z q u v : Patch) (D : ℝ), Apart l z (insert 0 V) →
      0 < D → (∀ i ∈ insert 0 V, ‖u i‖ ≤ D) → (∀ i ∈ insert 0 V, ‖v i‖ ≤ D) →
      let H := K*(1+log (shieldSize V))^m * D
      ∃ d e, Line (fun t : ℝ => shield a V (z+t • u) (q+t • v)) d e ∧
        |d| ≤ 2*exp 1*H ∧ |e| ≤ 8*exp 1*H^2 := by
  obtain ⟨K,m,hk,capLine⟩ := moving_cap
  have kp := zero_lt_one.trans_le hk
  refine ⟨1+K*2/(η*τ),m,le_add_of_nonneg_right (by positivity),?_⟩
  intro a l mar eta tol beta V z q u v D sep hd hu hv H
  obtain ⟨S,hs,pairs,sh⟩ := shield_factors V
  let r := a.pairTol*√a.β
  let W := 2/(η*τ)*D
  let F (i : Lattice × Lattice) (t : ℝ) :=
    cap (r*‖z i.1-z i.2+t • (u i.1-u i.2)‖) ‖q i.1-q i.2+t • (v i.1-v i.2)‖
  have eq : (fun t : ℝ => shield a V (z+t • u) (q+t • v)) = fun t => ∏ i ∈ S, F i t := by
    funext t
    rw [sh]
    simp only [F,r,Pi.add_apply,Pi.smul_apply,add_sub_add_comm,smul_sub]
  have scale : τ ≤ r := by
    unfold r
    rw [tol]
    exact le_mul_of_one_le_right ht.le (Real.one_le_sqrt.mpr beta)
  have wp : 0 < W := by unfold W; positivity
  have cover {x : ℝ} (hx : η*τ ≤ x) : 2*D ≤ W*x := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hx wp.le)
    unfold W
    field_simp
  have np := shieldSize_one V
  have logp := log_nonneg np
  have hp : 0 < H := by unfold H; positivity
  have less : K*(1+log (shieldSize V))^m*W ≤ H := by
    unfold H W
    rw [add_mul,add_mul]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by positivity))
    ring
  rw [eq]
  apply line_product S F np (by unfold shieldSize; exact_mod_cast hs) hp
  intro i hi
  obtain ⟨left,right,ne⟩ := pairs i hi
  have dist : η ≤ ‖z i.1-z i.2‖ :=
    (show η ≤ l by linarith only [mar.gap,eta,he]).trans (sep _ left _ right ne).le
  have dx : η*τ ≤ ‖z i.1-z i.2‖ :=
    (mul_le_of_le_one_right he.le (by linarith only [tol,mar.small] : τ ≤ 1)).trans dist
  have dy : η*τ ≤ r*‖z i.1-z i.2‖ := by
    rw [mul_comm η]
    exact mul_le_mul scale dist he.le (ht.trans_le scale).le
  have du : ‖u i.1-u i.2‖ ≤ 2*D :=
    (norm_sub_le _ _).trans ((add_le_add (hu _ left) (hu _ right)).trans_eq (two_mul D).symm)
  have dv : ‖v i.1-v i.2‖ ≤ 2*D :=
    (norm_sub_le _ _).trans ((add_le_add (hv _ left) (hv _ right)).trans_eq (two_mul D).symm)
  obtain ⟨d,e,line,d₁,d₂⟩ := capLine _ np (ht.trans_le scale) wp
    (z i.1-z i.2) (q i.1-q i.2) (u i.1-u i.2) (v i.1-v i.2) (he.trans_le dist)
    (du.trans (cover dx)) (dv.trans (cover dy))
  have unit : F i 0 ∈ Set.Icc (0:ℝ) 1 := step_unit _
  have nn : 0 ≤ 1-F i 0+(shieldSize V)⁻¹ :=
    add_nonneg (sub_nonneg.mpr unit.2) (inv_nonneg.mpr (zero_le_one.trans np))
  refine ⟨unit.1,unit.2,d,e,line,d₁.trans (mul_le_mul_of_nonneg_right less nn),?_⟩
  exact d₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) less 2) nn)

end Orient.Vib.Mod
