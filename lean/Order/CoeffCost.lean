import Order.AverageCoeffs

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

variable {ι : Type} [DecidableEq ι]

private lemma coeff_tails {I : Finset ι} {F G H : FieldOn ι} {R : ι → ℝ} {M : ℝ}
    {P : ι → Prop} {p d e : ι → ℝ} (hm : 0 ≤ M)
    (pay : Charges I M F G H R) (hp : Supported I P M p d e) :
    let A := ∑ i ∈ I, if P i then R i else 0
    |coeffG I F G p d - average I p G| ≤ M*A ∧
    |coeffH I F G H p d e - average I p H| ≤ 18*M^2*A := by
  intro A
  have row (i) (hi : i ∈ I) :
      |d i * average (I.erase i) p (delta F i)| ≤ M * (if P i then R i else 0) ∧
      |e i * average (I.erase i) p (delta F i) +
        2*d i * average (I.erase i) p (delta G i) +
        ∑ j ∈ I.erase i, d i*d j * average ((I.erase i).erase j) p (delta (delta F i) j)| ≤
          18*M^2 * (if P i then R i else 0) := by
    obtain ⟨_, hd, he, off⟩ := hp i hi
    by_cases active : P i
    swap
    · obtain ⟨di, ei⟩ := off active
      simp [active, di, ei]
    rw [ite_eq_left active]
    obtain ⟨_, single, T, total, pair⟩ := pay i hi
    have prob : ∀ j ∈ I.erase i, p j ∈ Set.Icc (0:ℝ) 1 :=
      fun j hj => (hp j (mem_of_mem_erase hj)).1
    have f : |average (I.erase i) p (delta F i)| ≤ R i :=
      average_bound prob fun S hS => (single S hS).1
    have g : |average (I.erase i) p (delta G i)| ≤ 8*M*R i :=
      average_bound prob fun S hS => (single S hS).2.1
    constructor
    · rw [abs_mul]
      exact mul_le_mul hd f (abs_nonneg _) hm
    have double : |∑ j ∈ I.erase i, d i*d j *
        average ((I.erase i).erase j) p (delta (delta F i) j)| ≤ M^2 * R i := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left total (sq_nonneg M))
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      have a := average_bound (I := (I.erase i).erase j) (p := p)
        (fun k hk => prob k (mem_of_mem_erase hk)) (pair j hj)
      rw [abs_mul, abs_mul, pow_two]
      exact mul_le_mul (mul_le_mul hd (hp j (mem_of_mem_erase hj)).2.1 (abs_nonneg _) hm)
        a (abs_nonneg _) (mul_self_nonneg M)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) double).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have first := mul_le_mul he f (abs_nonneg _) (sq_nonneg M)
    have mixed := mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
      g (abs_nonneg _) (by positivity)
    linarith only [first, mixed]
  unfold A
  constructor
  · rw [coeffG, add_sub_cancel_left, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (row i hi).1)
  rw [coeffH, add_assoc, add_sub_cancel_left, ← sum_add_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (row i hi).2)

lemma coefficients {I : Finset ι} {F G H : FieldOn ι} {R : ι → ℝ} {M : ℝ}
    {P : ι → Prop} {p d e q u v : ι → ℝ} (hm : 0 ≤ M)
    (pay : Charges I M F G H R) (hp : Supported I P M p d e) (hq : Supported I P M q u v)
    (matchP : ∀ i ∈ I, ¬ P i → p i = q i) :
    let A := ∑ i ∈ I, if P i then R i else 0
    |coeffG I F G p d - coeffG I F G q u| ≤ 10*M*A ∧
    |coeffH I F G H p d e - coeffH I F G H q u v| ≤ 144*M^2*A := by
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› (Classical.decEq ι)
  intro A
  have main (D : FieldOn ι) (c : ℝ) (hc : 0 ≤ c)
      (bound : ∀ i ∈ I, ∀ S ⊆ I.erase i, |delta D i S| ≤ c * R i) :
      |average I p D - average I q D| ≤ c * A := by
    refine (average_change (I := I) (f := D) (B := fun i => c * R i)
      (fun i hi => (hp i hi).1) (fun i hi => (hq i hi).1) bound).trans ?_
    unfold A
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    by_cases active : P i
    · rw [ite_eq_left active]
      apply mul_le_of_le_one_left (mul_nonneg hc (pay i hi).1)
      obtain ⟨p₀, p₁⟩ := (hp i hi).1
      obtain ⟨q₀, q₁⟩ := (hq i hi).1
      rw [abs_le]
      constructor <;> linarith only [p₀, p₁, q₀, q₁]
    simp [active, matchP i hi active]
  have triangle {a b x y r s : ℝ} (l : |a - x| ≤ r) (m : |x - y| ≤ s) (h : |b - y| ≤ r) :
      |a - b| ≤ r + s + r := by
    rw [abs_sub_comm] at h
    exact (abs_sub_le _ y _).trans (add_le_add ((abs_sub_le _ x _).trans (add_le_add l m)) h)
  obtain ⟨pg, ph⟩ := coeff_tails hm pay hp
  obtain ⟨qg, qh⟩ := coeff_tails hm pay hq
  have g := main G (8*M) (by positivity) fun i hi S hS => ((pay i hi).2.1 S hS).2.1
  have k := main H (108*M^2) (by positivity) fun i hi S hS => ((pay i hi).2.1 S hS).2.2
  exact ⟨(triangle pg g qg).trans_eq (by ring), (triangle ph k qh).trans_eq (by ring)⟩

end Orient.Vib.Mod
