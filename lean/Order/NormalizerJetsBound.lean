import Orient.Swap.Raw.Point
import Orient.Evo.Dyn.Reference
import Orient.Evo.Dyn.Stage
import Orient.Swap.Finite

/-! At a fixed period the same finite bound works for every refill channel.
This bound is used only for differentiation under the integral. -/
noncomputable section
open LJ Set Filter MeasureTheory Topology
open scoped Classical ENNReal
namespace Orient.Swap.Jet.Normalizer
open Concrete

variable {a : Params} {U : Correction} {j d : ℕ} {p : Period} {z : Plane}
  {C X : Cloud} {f : Patch}

private lemma exterior_lower (v : a.Valid) (cold : a.Cold) {N : ℕ} (card : C.card ≤ N) :
    let r := run a U;
    -(|a.β*a.μ| * N) - (∑ i ∈ Finset.range j, Evo.Dyn.intensity r i p) ≤ r.chem j p C := by
  intro r
  refine sub_le_sub ?_ (Finset.sum_le_sum fun i _ => Evo.Dyn.exit_le v cold U i p C)
  rw [← neg_mul]
  exact (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr card) (neg_nonpos.mpr (abs_nonneg _))).trans
    (mul_le_mul_of_nonneg_right (neg_abs_le _) (Nat.cast_nonneg _))

lemma finite_density_bound (v : a.Valid) (cold : a.Cold) (hi : (run a U).Input j)
    (hr : 0 < a.R j) (p : Period) :
    ∃ M : ℝ, ∀ ν A, newDensity (run a U) j p ν A ≤ M := by
  let r := run a U
  have hη := v.2.2.1
  have hκ : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨N,count⟩ := count_domain hη p
  obtain ⟨K,hk,H⟩ := energy_bound (a := a) (hi.1 j le_rfl) hη N
  let D := |a.β*a.μ| * N
  let B := Real.exp (D - (-D - ∑ i ∈ Finset.range j, Evo.Dyn.intensity r i p))
  let M := (N:ℝ) ^ (extend (patch (a.R j) false)).card
  have mn : 0 ≤ M := by unfold M; positivity
  have bp : 0 ≤ B := (Real.exp_pos _).le
  refine ⟨M * B * Real.exp (K+K),fun ν A => ?_⟩
  have g := gamma_range (a := a) (U := U) j p ν A
  by_cases pos : 0 < r.refill j p ν A
  · have good : Nonempty (completions a j p ν A false) := completion (l := r.spacing) pos
    obtain ⟨sep,card⟩ := supp_count good count
    have small : ν.2.1.card ≤ N := (Finset.card_le_card Finset.subset_union_left).trans card
    have bound : r.gamma j p ν A ≤ B := g.2.trans (Real.exp_le_exp.mpr
      (sub_le_sub (chem_bound cold.1 hκ card) (exterior_lower v cold small)))
    have loc : r.localH j p ν A ≤ K+K :=
      (le_abs_self _).trans (local_bound (V := r.U) hη hr hk H sep card)
    exact mul_le_mul (mul_le_mul (refill_bound r.spacing card) bound g.1 mn)
      (Real.exp_le_exp.mpr loc) (Real.exp_pos _).le (mul_nonneg mn bp)
  exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp pos) g.1)
    (Real.exp_pos _).le).trans (mul_nonneg (mul_nonneg mn bp) (Real.exp_pos _).le)

lemma finite_loss_bound (R d : ℕ) (M : ℝ) :
    ∃ K : ℝ, ∀ x ∈ Icc (0:ℝ) M, loss R d x * x ≤ K := by
  let Q := (R:ℝ)^d
  have hq : 0 ≤ Q := by unfold Q; positivity
  have ht : 0 ≤ threshold Q 0 0 := by unfold threshold; positivity
  refine ⟨Q*(1+threshold Q 0 0)^d*M + Q*2^d*d.factorial*Real.exp (0-0),fun x hx => ?_⟩
  exact (log_tail (P := Q) (g := 0) (m := d) hq le_rfl hx.1).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx.2 (by positivity)) le_rfl)

lemma uniform_here (v : a.Valid) (cold : a.Cold) (hi : (run a U).Input j) (hr : 0 < a.R j)
    (point : Pointwise (run a U) j d p z) (hc : (run a U).sectorOK j p C)
    (lab : (run a U).labels j C) (X : Cloud) :
    ∃ K : ℝ, ∀ᶠ u in 𝓝 (id : Map), ∀ A,
      Here X u 7 (integrand (run a U) j p z C lab.val A) K := by
  obtain ⟨M,hm⟩ := finite_density_bound v cold hi hr p
  obtain ⟨K,hk⟩ := finite_loss_bound (a.R j) d M
  refine ⟨K,?_⟩
  filter_upwards [point.near (X := X) v.2.2.1 hc lab] with u hu
  exact fun A => (hu A).weaken (hk _ ⟨density_nn A,hm _ A⟩)

lemma slices (v : a.Valid) (ht : a.τ ≤ 1/100) (hi : (run a U).Input j) (hr : 0 < a.R j) :
    Slices (fun x : Sample (a.topBit j+1) => integrand (run a U) j p z C f (cloud x)) := by
  refine .of_forall fun u => ?_
  let ν := moved (run a U) j p z C f u
  have m : Measurable fun x : Sample (a.topBit j+1) =>
      ENNReal.ofReal (newDensity (run a U) j p ν (cloud x)) :=
    Evo.Dyn.refill_meas v (Evo.Dyn.bit_meas v ht U p) (hi.1 j le_rfl).1 hr
      (measurable_const (a := ν.1)) (Evo.Dyn.Many.const ν.2.1) (measurable_const (a := ν.2.2))
      Evo.Dyn.draw_many
  change Measurable fun x : Sample (a.topBit j+1) => newDensity (run a U) j p ν (cloud x)
  simpa only [ENNReal.toReal_ofReal (density_nn _)] using m.ennreal_toReal

end Orient.Swap.Jet.Normalizer
