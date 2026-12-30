import Orient.Evo.Dyn.Expenses
import Orient.Evo.Dyn.Derivative

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {j : ℕ} {p : Period} {f g : Fn} {t : ℝ}

def Generator (r : Run) (j : ℕ) (p : Period) :=
  ∀ f, Nice r j p f → ∀ t ∈ unitTime,
    (instant r j p (fun X => arriving r j p t X * f X) t).toReal -
      (instant r j p (fun X => leaving r j p X * f X) t).toReal =
    intensity r j p * ((instant r j p (nextFn r j p f) t).toReal - (instant r j p f t).toReal)

lemma instant_congr (e : ∀ X, r.sectorOK j p X → f X = g X) :
    instant r j p f t = instant r j p g t := by
  apply integral_congr
  intro X _ _
  by_cases h : r.sectorOK j p X
  · rw [e _ h]
  simp [current,h]

lemma test_indep (r : Run) (j : ℕ) (p : Period) (f : Fn) (n : ℕ) :
    iterate r j p (testing r j p f) (n+1) =
      nextFn r j p (iterate r j p (testing r j p f) n) := by
  have d (k : ℕ) : (attempt r p j)^[k] (testing r j p f) =
      liftTest (iterate r j p (testing r j p f) k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext X c
      simp only [liftTest,iterate,Function.iterate_succ_apply']
      rw [ih]
      rfl
  funext X
  rw [iterate,Function.iterate_succ_apply',d]
  rfl

namespace Stage
variable (h : Stage r j p)
include h

lemma add_instant (mf : Borel f) (ht : t ∈ unitTime) :
    instant r j p (fun X => f X + g X) t = instant r j p f t + instant r j p g t := by
  simp only [instant,mul_add]
  exact integrate_add (((h.current_meas t ht).mul mf).sector _ _) _

lemma sector_zero (mf : Borel f) :
    SectorMeas (r.a.topBit j+1) p.domain (fun X => ENNReal.ofReal (r.W j p X) * f X) := by
  have m : Borel (fun X => ENNReal.ofReal (weight r j p X)) :=
    fun _ _ _ hX => (h.w _ hX).ennreal_ofReal
  intro n
  refine ((m.mul mf).sector (r.a.topBit j+1) p.domain n).congr ?_
  filter_upwards [ae_restrict_mem (LJ.Exp.measurableSet_lb (Fin n) p.domain_measurable)]
    with x hx
  refine Finset.sum_congr rfl fun w _ => ?_
  let X := marks x w
  change ENNReal.ofReal (weight r j p X) * f X = ENNReal.ofReal (r.W j p X) * f X
  by_cases sep : separated p r.a.η X
  · rw [weight,masked,ite_eq_left (marked_sector (LJ.Exp.mem_lb.mp hx) w sep)]
  have n : ¬r.sectorOK j p X := fun e => sep e.1
  simp [weight,masked,n,Run.W,hard_zero h.s.η sep]

lemma observable_of_nice {F : Test} (m : ∀ n, Nice r j p (iterate r j p F n)) :
    Observable r j p F :=
  ⟨fun n => h.sector_zero (m n).meas,fun n _ ht => h.finite (m n) ht⟩

lemma equation (hg : Generator r j p) (mf : Nice r j p f) (ht : t ∈ unitTime) :
    HasDerivWithinAt (fun u => (instant r j p f u).toReal)
      (intensity r j p * ((instant r j p (nextFn r j p f) t).toReal -
        (instant r j p f t).toReal)) unitTime t := by
  rw [← hg f mf t ht]
  exact h.differentiate mf ht

lemma conserved (hg : Generator r j p) : Conserved r j p := by
  intro t ht
  have v := h.equation hg (Nice.one _ _ _) ht
  have e : instant r j p (nextFn r j p 1) t = instant r j p 1 t :=
    instant_congr fun X ok => h.attempt_unit 1 X ok 0
  rwa [e,sub_self,mul_zero] at v

lemma weak_test (hg : Generator r j p) (m : Nice r (j+1) p f) : WeakTest r j p f := by
  have u := h.test_iter_nice m
  obtain ⟨b,fin,bf⟩ := m.bound
  refine ⟨h.observable_of_nice u,⟨(b * (ENNReal.ofReal (Real.exp (jumpBound r j p)) *
    r.Z j p)).toReal,fun n t ht => ?_⟩,fun n t ht => ?_⟩
  · exact ENNReal.toReal_mono (ENNReal.mul_ne_top fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.z))
      (h.instant_bound (fun X ok => h.test_iter_bound bf fin n X ok 0) fin ht)
  simp only [orbit,test_indep,Pi.zero_apply,sub_zero]
  exact h.equation hg (u n) ht

lemma weak_charge (hg : Generator r j p) : WeakCharge r j p := by
  refine ⟨h.observable_of_nice h.iterate_nice,fun n t ht => ?_⟩
  let F := iterate r j p (bill r j p)
  have e : (instant r j p (F (n+1)) t).toReal =
      (instant r j p (F 1) t).toReal + (instant r j p (nextFn r j p (F n)) t).toReal := by
    rw [instant_congr (g := fun X => F 1 X + nextFn r j p (F n) X)
      (fun _ ok => h.iterate_add n ok),h.add_instant (h.iterate_nice 1).meas ht,
      ENNReal.toReal_add (h.finite (h.iterate_nice 1) ht)
        (h.finite (h.next_nice (h.iterate_nice n)) ht)]
  change HasDerivWithinAt (fun u => (instant r j p (F n) u).toReal)
    (intensity r j p * ((instant r j p (F (n+1)) t).toReal - (instant r j p (F n) t).toReal) -
      intensity r j p * (instant r j p (F 1) t).toReal) _ _
  rw [e,add_sub_assoc,mul_add,add_sub_cancel_left]
  exact h.equation hg (h.iterate_nice n) ht

end Stage
end Orient.Evo.Dyn
