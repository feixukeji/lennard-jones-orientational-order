import Order.IdealCost
import Order.IdealLog
import Order.IdealEnergy
import Order.SeamPositions
import Orient.Swap.End.Price

noncomputable section
open LJ LJ.Local Set Filter Real
open scoped Classical ENNReal
namespace Orient.Swap.End
open Concrete

def referenceSeam (r : Run) (j : ℕ) (p q : Period) (ν : Channel) :=
  ∀ e ∈ r.seams j p ν, e.periodic = true →
    separated q r.a.η e.physical ∧ (∀ x ∈ e.physical, x.1 ∈ q.domain) ∧
    0 < r.W j q e.physical ∧
    |unpinned r j p q ν e + log (r.W j q e.physical)| ≤ r.a.margin j/3

theorem periodic_weight : Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j →
    ∀ p q ν, r.reference j q → q.angle = r.fitAngle j p ν → referenceSeam r j p q ν := by
  intro w
  filter_upwards [Evo.Low.ideal_cost w,Evo.Low.ideal_energy w,Evo.Low.small_event w,
    Evo.Low.fine_event w,Evo.Low.tail_small w,Evo.Low.scales w,available w,
    Rec.Fibre.interior Rigid.charts w] with a cost energy sm fine tail sc av it
  intro num valid cold U hu j inp sp p q ν ref ha e he ht
  let r := run a U
  let u := Run.periodField (a.M j) e.field
  have tor : torus a j (r.spacing j) p ν = q := torus_eq (r := r) (p := p) (ν := ν) ref ha
  have pos : 0 ≤ a.margin j := by
    have := (show Numeric a from num).big
    have h : 0 < a.C := by linarith
    have := cold.1
    unfold Params.margin; positivity
  have h := he.2.2
  cases ho : e.oldCore with
  | true =>
    simp only [ht,ho,↓reduceIte] at h
    have ok : r.sectorOK j q e.physical ∧ r.bad j q e.physical ∧ 0 < r.W j q e.physical := by
      rw [← tor]
      exact h
    refine ⟨ok.1.1,fun x m => (ok.1.2 x m).1,ok.2.2,?_⟩
    simp only [unpinned,ht,ho,↓reduceIte,neg_add_cancel,abs_zero]
    exact div_nonneg pos (by norm_num)
  | false =>
    obtain ⟨x,hx⟩ := seam_positions cold.1 ref ha he ht ho
    simp only [ht,ho,Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨sep,weight,bound⟩ := Evo.Low.ideal_log (a := a) (U := U) (j := j) num valid cold
      sm fine tail sc av inp sp ref it u (energy num valid cold U hu j inp u) h x
    rw [hx]
    refine ⟨sep,?_,weight,?_⟩
    · intro y m
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp m
      exact (q.wrap_spec _).1
    simp only [unpinned,ht,ho,Bool.false_eq_true,↓reduceIte]
    rw [← neg_sub,neg_add_eq_sub,abs_sub_comm]
    exact bound.trans (cost j)

end Orient.Swap.End
