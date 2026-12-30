import Order.SeamFibre
import Order.StitchGeometry
import Orient.Swap.Pin
import Order.PeriodicLabelsLifts
import Order.PeriodicLabelsPin

noncomputable section
open LJ LJ.Local Real MeasureTheory
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

namespace PeriodicLabels

private lemma count_at {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (c : End.Context a U j p q ν) (ps : PinScale a) (A : Cloud)
    (dom : ∀ z ∈ A, z.1 ∈ q.domain) :
    let r := run a U
    fibreMass r j p q ν true true A ≤
      if r.bad j q A then ENNReal.ofReal (r.W j q A * r.pinMass j p ν A) else 0 := by
  intro r
  let f := term r j p q ν A
  let S := Function.support f
  have supported : (∑' z : S, f z.val) = ∑' z, f z :=
    tsum_subtype_eq_of_support_subset (Set.Subset.refl (Function.support f))
  refine (fibre_le r j p q ν A).trans (supported.symm.le.trans ?_)
  by_cases hit : Nonempty S
  · have info (z : S) : Accepted r j p q ν A z.val := accepted c dom z.property
    obtain ⟨s⟩ := hit
    let F : S → Lifts a j (r.spacing j) p ν A :=
      fun z => ⟨fieldOf r j p q ν z.val,(info z).sewn⟩
    have inj : Function.Injective F := by
      intro z t eq
      exact Subtype.ext (field_inj (r := r) (j := j) (p := p) (ν := ν) c.cold.1 dom
        (info z).sub (info t).sub (congrArg Subtype.val eq))
    rw [ite_eq_left (info s).bad,ENNReal.ofReal_mul (info s).pos.le,
      pin_sum c ps (info s).sep,← ENNReal.tsum_mul_left]
    let g := fun u : Lifts a j (r.spacing j) p ν A => ENNReal.ofReal (r.W j q A) *
      ENNReal.ofReal (exp (-pinEnergy (a.R j) (Run.periodField (a.M j) u.val)))
    exact (tsum_congr (g := fun z => g (F z)) fun z => (info z).cost).le.trans
      (ENNReal.tsum_comp_le_tsum_of_injective inj g)
  have empty : IsEmpty S := not_nonempty_iff.mp hit
  rw [tsum_empty]
  exact bot_le

end PeriodicLabels

theorem periodic_count {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (c : End.Context a U j p q ν) (ps : PinScale a) :
    let r := run a U
    integrate (a.topBit j+1) q.domain (fibreMass r j p q ν true true) ≤ r.Zot j p q ν := by
  intro r
  exact PeriodicLabels.mass_domain (PeriodicLabels.count_at c ps)

end Orient.Swap.Str
