import Order.Translation
import Orient.Design.Basic

open MeasureTheory LJ LJ.Local Set
open scoped ENNReal Classical
namespace Orient.Concrete

private lemma install_zero (r : Run) (p : Period) (j : ℕ) : install r p j 0 = 0 := by
  funext X c
  simp [install]

private lemma attempt_zero (r : Run) (p : Period) (j : ℕ) : attempt r p j 0 = 0 := by
  funext X c
  simp [attempt,integrate]

private lemma jump_zero (r : Run) (p : Period) (j : ℕ) : jump r p j 0 = 0 := by
  have e (n : ℕ) : (attempt r p j)^[n] 0 = 0 :=
    Function.iterate_fixed (attempt_zero r p j) n
  funext X c
  simp [jump,e]

lemma paths_lift (r : Run) (p : Period) (j : ℕ) :
    ∀ᵐ a ∂paths r j p, p.lift a.2.1 = a.2.1 := by
  let B := {a : Output | ¬ p.lift a.2.1 = a.2.1}
  have mb : MeasurableSet B := (measurableSet_eq_fun
    (p.measurable_lift.comp measurable_snd.fst) measurable_snd.fst).compl
  have e (z : Config × Config) :
      (fun X c => B.indicator (fun _ => (1:ℝ≥0∞))
        (p.lift z.1,p.lift (points X),c,decide (r.bad j p X)) : Test) = 0 := by
    funext X c
    apply indicator_of_notMem
    exact not_not.mpr (lift_idem p (points X))
  have f (s : List ℕ) :
      s.foldr (fun i g => install r p i (jump r p i g)) (install r p j 0) = 0 := by
    induction s with
    | nil => exact install_zero _ _ _
    | cons i s ih => rw [List.foldr_cons,ih,jump_zero,install_zero]
  rw [ae_iff]
  change paths r j p B = 0
  unfold paths
  split
  · next h =>
    rw [h.choose_spec B mb]
    unfold law
    simp only [e,f,Pi.zero_apply,lintegral_zero]
  · simp

end Orient.Concrete
