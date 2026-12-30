import Orient.Evo.Incoming

/-! The finite histories in the definition of the ODE and the diagonal history
give the same incoming operator, including its coordinate derivatives. -/
noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical ENNReal
namespace Orient.Concrete
variable (a : Params) (U : Correction) (j : ℕ)

abbrev past := frame a (history a U j)

lemma prelim_agrees {i : ℕ} (h : i ≤ j) (p : Period) (z : Plane) (X : Cloud) :
    (past a U j).prelim i p z X = (run a U).prelim i p z X := by
  change prelim a (past a U j).spacing i p z X = prelim a (run a U).spacing i p z X
  unfold prelim total weight
  simp only [past,spacing_agrees a U h]

lemma exit_agrees {i : ℕ} (h : i ≤ j) (p : Period) (X : Cloud) :
    (past a U j).exitRate i p X = (run a U).exitRate i p X := by
  simp only [Run.exitRate,prelim_agrees a U j h]
  rfl

lemma bits_agree (p : Period) (X A : Cloud) :
    (past a U j).bits j p X A = (run a U).bits j p X A := by
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun k hk => ?_
  have hk' : k ≤ a.topBit j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  obtain ⟨g,c⟩ := frozen a U hk' p X x.1
  unfold Run.bit Run.survival Run.args
  rw [← g,← c]
  rfl

lemma selections_agree (p : Period) (ν : Channel) (A : Cloud) :
    (past a U j).old j p ν A = (run a U).old j p ν A ∧
    (past a U j).refill j p ν A = (run a U).refill j p ν A := by
  have w (o : Bool) : weight a (past a U j).spacing j p ν A o =
      weight a (run a U).spacing j p ν A o := by
    simp only [weight,past,spacing_agrees a U (le_refl j)]
  exact ⟨congrArg₂ (· / ·) (w true)
    (congrArg (1 + ·) (prelim_agrees a U j le_rfl p ν.1 (ν.2.1 ∪ A))),w false⟩

structure Agree (r s : Run) (j : ℕ) : Prop where
  params : r.a = s.a
  correction : r.U j = s.U j
  keep : r.retained = s.retained
  pol : r.polygon = s.polygon
  deg : r.refillDegree = s.refillDegree
  loc : r.localH j = s.localH j
  exit : ∀ i ≤ j, ∀ p X, r.exitRate i p X = s.exitRate i p X
  bits : ∀ p X A, r.bits j p X A = s.bits j p X A
  sel : ∀ p ν A, r.old j p ν A = s.old j p ν A ∧ r.refill j p ν A = s.refill j p ν A

private lemma corr_eq : (past a U j).U j = (run a U).U j :=
  Eq.trans (b := history a U j j) rfl rfl

private lemma loc_eq : (past a U j).localH j = (run a U).localH j := by
  change localH a (history a U j) j = localH a (trajectory a U) j
  unfold localH
  rw [history_agrees a U le_rfl]

lemma agree : Agree (past a U j) (run a U) j :=
  ⟨Eq.trans (b := a) rfl rfl,corr_eq a U j,Eq.trans (b := retained a) rfl rfl,
    Eq.trans (b := polygon a) rfl rfl,Eq.trans (b := 16) rfl rfl,loc_eq a U j,
    fun _ h => exit_agrees a U j h,bits_agree a U j,
    selections_agree a U j⟩

namespace Agree
variable {r s : Run} {j : ℕ} (h : Agree r s j)
include h

lemma gamma (p : Period) (ν : Channel) (A : Cloud) : r.gamma j p ν A = s.gamma j p ν A := by
  have e (X : Cloud) : r.chem j p X = s.chem j p X := by
    rw [Run.chem,Run.chem,h.params]
    exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun i hi =>
      h.exit _ (Finset.mem_range.mp hi).le _ _)
  simp only [Run.gamma,e,h.bits,Run.crossFactor,h.keep,h.params]

lemma Zn (p : Period) (ν : Channel) : r.Zn j p ν = s.Zn j p ν := by
  have e (A) := (h.sel p ν A).2
  simp only [Run.Zn,Run.integralAt,e,h.gamma,h.params,h.pol,h.loc]

lemma coeff (p : Period) (z : Plane) (t : ℝ) (C D : Cloud)
    (f : Lattice → Plane) (A : Cloud) :
    r.coeff j p z t C D f A = s.coeff j p z t C D f A := by
  have u (ν A) := (h.sel p ν A).1
  have v (ν A) := (h.sel p ν A).2
  have b : r.band j = s.band j := by rw [Run.band,Run.band,h.params]
  funext x
  simp only [Run.coeff,u,v,h.Zn,h.gamma,h.exit j le_rfl,
    b,h.pol,Run.cutoff,Run.refillCost,h.deg,h.loc,h.params]

lemma incoming (p : Period) (z : Plane) (t : ℝ) (X : Cloud)
    (ops : List (Plane × Fin 2)) (V : Correction) :
    r.incoming j p z t X ops V = s.incoming j p z t X ops V := by
  unfold Run.incoming Run.labels Run.band
  rw [h.params]
  simp only [h.coeff]

lemma iff_solves (V : ℝ → Correction) : solves r j V ↔ solves s j V := by
  simp only [solves,h.incoming,Run.sectorOK,h.correction,h.params]

end Agree

lemma incoming_agrees (p : Period) (z : Plane) (t : ℝ) (X : Cloud)
    (ops : List (Plane × Fin 2)) (V : Correction) :
    (past a U j).incoming j p z t X ops V = (run a U).incoming j p z t X ops V := by
  exact (agree a U j).incoming p z t X ops V

lemma solves_agrees (V : ℝ → Correction) :
    solves (past a U j) j V ↔ solves (run a U) j V := by
  exact (agree a U j).iff_solves V

end Orient.Concrete
