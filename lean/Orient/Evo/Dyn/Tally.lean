import Orient.Evo.Dyn.Add

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j : ℕ}

lemma interchange {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, ∑' n, f i n = ∑' n, ∑ i ∈ s, f i n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha,ih,ENNReal.tsum_add]

lemma meas_attempt_series {f : ℕ → Test} (h : ∀ n, MeasAttempt r p j (f n)) :
    MeasAttempt r p j (series f) := by
  have e (ν c) : fill r p j (series f) ν c = fun D => ∑' n, fill r p j (f n) ν c D := by
    funext D
    simp only [fill,series,ENNReal.tsum_mul_left]
  constructor
  · intro X c
    have t : atCentre r p j (series f) X c = fun z => ∑' n, atCentre r p j (f n) X c z := by
      funext z
      unfold atCentre
      rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,← interchange]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun A _ => ?_)
      conv_rhs => rw [ENNReal.tsum_comm]
      refine tsum_congr fun v => ?_
      dsimp only
      rw [e,integrate_tsum (fun n => (h n).2 _ _),ENNReal.tsum_mul_left]
    rw [t]
    exact AEMeasurable.tsum (fun i => (h i).1 X c)
  intro ν c m
  have t : integrand (r.a.topBit j+1) (fill r p j (series f) ν c) m =
      fun x => ∑' n, integrand (r.a.topBit j+1) (fill r p j (f n) ν c) m x := by
    funext x
    rw [e]
    exact interchange _ _
  rw [t]
  exact AEMeasurable.tsum (fun i => (h i).2 ν c m)

lemma meas_back_series {f : ℕ → Test} (h : ∀ n, MeasBack r p j (f n)) :
    MeasBack r p j (series f) := by
  induction j generalizing f with
  | zero => trivial
  | succ i ih =>
    simp only [MeasBack] at h
    rw [MeasBack,install_tsum]
    constructor
    · intro m
      let g := fun n => install r p (i+1) (f n)
      have t (k : ℕ) : (attempt r p i)^[k] (series g) =
          series fun n => (attempt r p i)^[k] (g n) := by
        induction k with
        | zero => rfl
        | succ k hk =>
          simp only [Function.iterate_succ_apply',hk]
          exact attempt_tsum fun n => (h n).1 k
      rw [t]
      exact meas_attempt_series fun n => (h n).1 m
    rw [jump_tsum (fun n => (h n).1)]
    exact ih fun n => (h n).2

lemma tally_meas (h : MeasEvents r j p) : BackMeas r j p tally := by
  have e (S) : series (fun n => terminal r j p (tail n) S) = tally := by
    funext X c
    change (∑' n, terminal r j p (tail n) S X c) = (c:ℝ≥0∞)
    rw [tsum_eq_sum (s := Finset.range c) (fun n hn => by
      have w : ¬ n < c := mt Finset.mem_range.mpr hn
      simp [terminal,tail,indicator,w])]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞)) (fun n hn => by
      simp [terminal,tail,indicator,Finset.mem_range.mp hn])]
    simp
  constructor
  · rw [← e (points ∅)]
    exact meas_back_series fun n => (h _ (tail_meas n)).2 _
  have t : (fun z : Config × Config => back r p j tally (plain z.2 p) (initialCost p z)) =
      fun z => ∑' n, event r j p (tail n) z := by
    funext z
    rw [← e z.1,back_tsum (fun n => (h _ (tail_meas n)).2 z.1)]
    rfl
  rw [t]
  exact AEMeasurable.tsum fun n => (h _ (tail_meas n)).1

end Orient.Evo.Dyn
