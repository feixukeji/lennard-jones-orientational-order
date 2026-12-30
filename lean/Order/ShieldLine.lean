import Order.FlatStep
import Order.BumpLine
import Order.ShieldFactors
import Order.LineProduct
import Orient.Vib.Mod.Periodic

/-! Directional derivatives of the all-pairs cutoff. We keep a polynomial
in the logarithm of the number of pairs until summing the dyadic scales. -/
noncomputable section
open LJ Real Finset Filter Topology
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

private lemma step_pair : ∃ (K : ℝ) (m : ℕ), 1 ≤ K ∧
    ∀ (N : ℝ), 1 ≤ N → ∀ x : ℝ,
      let A := K*(1+log N)^m*(step01 x + N⁻¹)
      |deriv step01 x| ≤ A ∧ |deriv (deriv step01) x| ≤ A := by
  obtain ⟨K,m,hk,f⟩ := flat_step 1
  obtain ⟨L,n,hl,g⟩ := flat_step 2
  refine ⟨max K L,m+n,hk.trans (le_max_left _ _),?_⟩
  intro N hn x A
  have hp := zero_lt_one.trans_le hn
  have q : 1 ≤ 1+log N := le_add_of_nonneg_right (log_nonneg hn)
  have he : 0 ≤ step01 x + N⁻¹ := add_nonneg (step_unit x).1 (by positivity)
  have u : |deriv step01 x| ≤ K*(1+log N)^m*(step01 x+N⁻¹) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using f N hn x
  have v : |deriv (deriv step01) x| ≤ L*(1+log N)^n*(step01 x+N⁻¹) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using g N hn x
  have k := zero_le_one.trans hk
  have l := zero_le_one.trans hl
  constructor
  · exact u.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ q (Nat.le_add_right _ _)) (pow_nonneg (zero_le_one.trans q) _)
      (k.trans (le_max_left _ _))) he)
  exact v.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _)
    (pow_le_pow_right₀ q (Nat.le_add_left _ _)) (pow_nonneg (zero_le_one.trans q) _)
    (l.trans (le_max_right _ _))) he)

theorem bump_line : ∃ (K : ℝ) (m : ℕ), 1 ≤ K ∧
    ∀ N : ℝ, 1 ≤ N → ∀ x v : Plane,
      let A := K*(1+log N)^m*‖v‖
      ∃ d e, Line (fun t : ℝ => bump (x+t • v)) d e ∧
        |d| ≤ A*(1-bump x+N⁻¹) ∧ |e| ≤ A^2*(1-bump x+N⁻¹) := by
  obtain ⟨K,m,hk,h⟩ := step_pair
  refine ⟨2*K,m,by linarith,?_⟩
  intro N hn x v A
  have pos := zero_lt_one.trans_le hn
  have g := log_nonneg hn
  have u : 1 ≤ K*(1+log N)^m :=
    one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (by linarith))
  have eq : 1-bump x+N⁻¹ = step01 (‖x‖-1)+N⁻¹ := by rw [bump_eq,sub_sub_cancel]
  have p := (step_unit (‖x‖-1)).1
  rw [eq]
  by_cases small : ‖x‖ < 1
  · refine ⟨0,0,(Line.const 1).congr ?_,?_,?_⟩
    · have t : ContinuousAt (fun s : ℝ => ‖x+s • v‖) 0 := by fun_prop
      filter_upwards [t.eventually (gt_mem_nhds (show ‖x+(0:ℝ) • v‖ < 1 by simpa))] with y hy
      exact fall_one (by norm_num) hy.le
    · rw [abs_zero]
      unfold A
      have := zero_le_one.trans hk
      positivity
    rw [abs_zero]
    positivity
  obtain ⟨d,e,line,a,b⟩ := radius_step x v (le_of_not_gt small)
  have w := h N hn (‖x‖-1)
  rw [show A = 2*(K*(1+log N)^m)*‖v‖ by unfold A; ring]
  exact flat_bump u (by positivity) line a b w.1 w.2

def shieldSize (V : Finset Lattice) := ((V.card:ℝ)+1)^2

lemma shieldSize_one (V : Finset Lattice) : 1 ≤ shieldSize V :=
  one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem shield_line : ∃ (K : ℝ) (m : ℕ), 1 ≤ K ∧
    ∀ {a : Params} {l : ℝ}, Margin a l → ∀ (V : Finset Lattice) (z q v : Patch)
      (D : ℝ), (∀ i ∈ insert 0 V, ∀ j ∈ insert 0 V, i ≠ j → l ≤ ‖z i-z j‖) →
      0 < D → (∀ i ∈ insert 0 V, ‖v i‖ ≤ D) →
      let H := K*(1+log (shieldSize V))^m * ((2*D)/(a.pairTol*√a.β*l))
      ∃ d e, Line (fun t : ℝ => shield a V z (q+t • v)) d e ∧
        |d| ≤ 2*exp 1*H ∧ |e| ≤ 8*exp 1*H^2 := by
  obtain ⟨K,m,hk,f⟩ := bump_line
  refine ⟨K,m,hk,?_⟩
  intro a l mar V z q v D sep hd bound H
  obtain ⟨S,hs,pairs,sh⟩ := shield_factors V
  let R := fun i : Lattice × Lattice => a.pairTol*√a.β*‖z i.1-z i.2‖
  let F := fun (i : Lattice × Lattice) (t : ℝ) =>
    cap (R i) ‖(q+t • v) i.1-(q+t • v) i.2‖
  have eq : (fun t : ℝ => shield a V z (q+t • v)) =
      (fun t => ∏ i ∈ S, F i t) := funext fun _ => sh ..
  rw [eq]
  have np := shieldSize_one V
  have logp := log_nonneg np
  have pl : 0 < l := by linarith [mar.eta,mar.gap]
  have b := mar.beta
  have a₁ := mar.tol
  have k := zero_lt_one.trans_le hk
  have ph : 0 < H := by unfold H; positivity
  apply line_product S F np (by unfold shieldSize; exact_mod_cast hs) ph
  intro i hi
  have mem := pairs i hi
  have low : a.pairTol*√a.β*l ≤ R i := by
    unfold R
    exact mul_le_mul_of_nonneg_left (sep _ mem.1 _ mem.2.1 mem.2.2) (by positivity)
  have r : 0 < R i := lt_of_lt_of_le (by positivity) low
  let x := (R i)⁻¹ • (q i.1-q i.2)
  let y := (R i)⁻¹ • (v i.1-v i.2)
  have val (t : ℝ) : F i t = bump (x+t • y) := by
    rw [show F i t = _ from bump_scale r _,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      add_sub_add_comm,← smul_sub,smul_add,smul_comm (R i)⁻¹ t]
  have ny : ‖y‖ ≤ 2*D/(a.pairTol*√a.β*l) := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul]
    have both : ‖v i.1-v i.2‖ ≤ 2*D :=
      (norm_sub_le _ _).trans (by linarith [bound _ mem.1,bound _ mem.2.1])
    exact (div_le_div_of_nonneg_right both r.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) low)
  have less : K*(1+log (shieldSize V))^m*‖y‖ ≤ H :=
    mul_le_mul_of_nonneg_left ny (by positivity)
  have p : F i 0 ∈ Set.Icc (0:ℝ) 1 := step_unit _
  obtain ⟨d,e,line,d₁,d₂⟩ := f _ np x y
  have t : 1-F i 0+(shieldSize V)⁻¹ = 1-bump x+(shieldSize V)⁻¹ := by
    rw [val,zero_smul,add_zero]
  have nn : 0 ≤ 1-bump x+(shieldSize V)⁻¹ := by
    rw [← t]
    exact add_nonneg (sub_nonneg.mpr p.2) (inv_nonneg.mpr (zero_le_one.trans np))
  refine ⟨p.1,p.2,d,e,line.congr (.of_forall val),?_,?_⟩
  · rw [t]; exact d₁.trans (mul_le_mul_of_nonneg_right less nn)
  rw [t]
  exact d₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) less 2) nn)

end Orient.Vib.Mod
