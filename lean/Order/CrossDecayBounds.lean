import Order.NormalizerJetsBound

noncomputable section
open LJ Set Real
open scoped Classical
namespace Orient.Swap.Jet.CrossDecay
open Concrete

private lemma list_range {α : Type} (L : List α) (f : α → ℝ)
    (h : ∀ x, f x ∈ Icc (0:ℝ) 1) : (L.map f).prod ∈ Icc (0:ℝ) 1 := by
  induction L with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons x L ih => exact mul_range (h x) ih

private lemma regular_range (a : Params) (j : ℕ) (X T : Patch) :
    regularity a j X T ∈ Icc (0:ℝ) 1 := by
  unfold regularity
  dsimp only
  refine mul_range (mul_range (mul_range ?_ ?_) ?_) ?_
  · exact prod_range fun _ _ => step_range _
  · refine prod_range fun _ _ => ?_
    split
    · exact step_range _
    exact ⟨zero_le_one,le_rfl⟩
  · exact prod_range fun _ _ => prod_range fun _ _ => list_range _ _ fun _ => step_range _
  exact prod_range fun _ _ => list_range _ _ fun _ => step_range _

private lemma times_le {x y : ℝ} (h : x ∈ Icc (0:ℝ) 1) (k : y ≤ 1) : x*y ≤ 1 :=
  (mul_le_of_le_one_right h.1 k).trans h.2

private lemma detect_le (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel) (Y : Cloud) :
    detect a j l p ν Y ≤ 1 := by
  have tr (x : Plane × Bits) : trigger a l j (support p Y) x ≤ 1 := by
    unfold trigger
    split
    · exact le_rfl
    exact sub_le_self _ (div_nonneg (tsum_nonneg fun _ => (star_range ..).1) (by norm_num))
  unfold detect
  dsimp only
  exact times_le (mul_range (step_range _) (step_range _))
    (sub_le_self _ (Finset.prod_nonneg fun x _ => sub_nonneg.mpr
      (times_le (step_range _) (tr x))))

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel} {A : Cloud} {N : ℕ}

-- Count completions before normalizing. This estimate allows arbitrary colours.
lemma old_bound (l : ℕ → ℝ) (card : (ν.2.1 ∪ A).card ≤ N) :
    old a l j p ν A ≤ (N:ℝ) ^ (extend (patch (a.R j) true)).card := by
  refine (div_le_self (show 0 ≤ weight a l j p ν A true from le_max_left _ _)
    (le_add_of_nonneg_right (prelim_nonneg ..))).trans ?_
  refine max_le (by positivity) (tsum_le_of_sum_le' (by positivity) fun S => ?_)
  have b : (S.card:ℝ) ≤ (N:ℝ) ^ (extend (patch (a.R j) true)).card := by
    exact_mod_cast (completion_count S).trans (Nat.pow_le_pow_left card _)
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans (by simpa)
  exact times_le (mul_range (prod_range fun _ _ => step_range _)
    (prod_range fun _ _ => star_range ..)) (times_le (regular_range ..) (detect_le ..))

lemma refill_local (v : a.Valid) (hi : (run a U).Input j) (hr : 0 < a.R j)
    (p : Period) (N : ℕ) :
    let r := run a U
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ν A, (ν.2.1 ∪ A).card ≤ N →
      r.refill j p ν A * exp (r.localH j p ν A) ≤ M := by
  intro r
  obtain ⟨K,hk,H⟩ := energy_bound (a := a) (hi.1 j le_rfl) v.2.2.1 N
  refine ⟨(N:ℝ) ^ (extend (patch (a.R j) false)).card * exp (K+K),by positivity,
    fun ν A card => ?_⟩
  by_cases pos : 0 < r.refill j p ν A
  · obtain ⟨X,hX⟩ := completion (a := a) (j := j) (l := r.spacing) (ν := ν)
      (A := A) (p := p) (o := false) pos
    have loc : r.localH j p ν A ≤ K+K :=
      (le_abs_self _).trans (local_bound (V := r.U) v.2.2.1 hr hk H hX.1 card)
    exact mul_le_mul (refill_bound r.spacing card) (exp_le_exp.mpr loc)
      (exp_pos _).le (by positivity)
  exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp pos) (exp_pos _).le).trans (by positivity)

private lemma exterior_lower (v : a.Valid) (cold : a.Cold) {C : Cloud} (card : C.card ≤ N) :
    let r := run a U;
    -(|a.β*a.μ| * N) - (∑ i ∈ Finset.range j, Evo.Dyn.intensity r i p) ≤ r.chem j p C := by
  intro r
  refine sub_le_sub ?_ (Finset.sum_le_sum fun i _ => Evo.Dyn.exit_le v cold U i p C)
  rw [← neg_mul]
  exact (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr card) (neg_nonpos.mpr (abs_nonneg _))).trans
    (mul_le_mul_of_nonneg_right (neg_abs_le _) (Nat.cast_nonneg _))

lemma gamma_cross (v : a.Valid) (cold : a.Cold) (U : Correction) (j : ℕ) (p : Period) (N : ℕ) :
    let r := run a U
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν A, (ν.2.1 ∪ A).card ≤ N →
      r.gamma j p ν A ≤ B * r.crossFactor p ν.2.1 A := by
  intro r
  have hκ : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let L := |a.β*a.μ| * N
  let B := exp (L - (-L - ∑ i ∈ Finset.range j, Evo.Dyn.intensity r i p))
  have bp : 0 ≤ B := (exp_pos _).le
  refine ⟨B,bp,fun ν A card => ?_⟩
  have small : ν.2.1.card ≤ N := (Finset.card_le_card Finset.subset_union_left).trans card
  have chem : exp (r.chem j p (ν.2.1 ∪ A) - r.chem j p ν.2.1) ≤ B :=
    exp_le_exp.mpr (sub_le_sub (chem_bound cold.1 hκ card) (exterior_lower v cold small))
  have nn := (cross_range r p ν.2.1 A).1
  rw [Run.gamma]
  split
  · exact (mul_le_of_le_one_right (mul_nonneg (exp_pos _).le nn)
      (bits_range (a := a) (U := U) j p _ _).2).trans (mul_le_mul_of_nonneg_right chem nn)
  exact mul_nonneg bp nn

lemma tilt (v : a.Valid) (cold : a.Cold) (U : Correction) (j : ℕ) (p : Period)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (X Y : Cloud) :
    let r := run a U
    exp (-(t*(r.exitRate j p X-r.exitRate j p Y))) ≤ exp (Evo.Dyn.intensity r j p) := by
  intro r
  have hκ : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have nn (Z : Cloud) : 0 ≤ r.exitRate j p Z := exit_nonneg cold.1 hκ j p Z
  refine exp_le_exp.mpr (le_trans ?_ (Evo.Dyn.exit_le v cold U j p Y))
  linarith only [mul_nonneg ht.1 (nn X),mul_le_of_le_one_left (nn Y) ht.2]

end Orient.Swap.Jet.CrossDecay
