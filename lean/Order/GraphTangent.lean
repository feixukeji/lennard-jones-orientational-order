import Order.MotionTest

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {G : Net b p y l q}
    {F H : b.Space → ℝ} {a : Params} {n m : ℕ} {I J : Finset (TestIndex b m)}

lemma graph_tangent (bf : G.bounds false c C F) (bh : G.bounds true c C H)
    (hc : 0 < c) (hC : 0 < C) (A : Frames b) (sub : J ⊆ I)
    (P : MassPath (G.lattice F a n I)) (Q : MassPath (G.physicalEnergy H A a n (I \ J)))
    (ht : 0 < t)
    (g : ForceFamily (P.energy t) (probability (P.energy t)))
    (pen : ∀ v, g.penalty v = G.physicalCost A c t v)
    (loss : InputVec b → ℝ)
    (force : ∀ z v, fderiv ℝ (energyDelta A F H) z v + G.wallFunctional A a n I J z v ≤
      g.eval z v + g.penalty v/2 + loss z)
    (int : Integrable (fun z => energyDelta A F H z + G.wallResponse A a n I J z + loss z)
      (probability (P.energy t))) :
    Q.logZ t - P.logZ t ≤
      (∫ z, energyDelta A F H z + G.wallResponse A a n I J z + loss z
        ∂probability (P.energy t)) + g.expense/2 := by
  let sys := G.physicalSystem H A a n (I \ J) t (P.tilt t)
  have value : (fun z => sys.defect (P.energy t) z + loss z) =
      fun z => energyDelta A F H z + G.wallResponse A a n I J z + loss z :=
    funext fun z => congrArg (· + loss z) (G.response_value A a n sub F H P t z)
  let u : Tangent (P.energy t) (probability (P.energy t)) sys :=
    { g := g
      loss := loss
      curvature := by
        intro z v
        rw [pen]
        exact physical_support bh hc hC A ht z v
      change := by
        intro z v
        refine (response_force bf bh hc hC A sub P ht z v).trans_le ?_
        rw [← G.functional_apply]
        exact force z v
      integrable := by rw [value]; exact int }
  have est := P.tangent_pressure Q ht sys (G.total_energy H A a n (I \ J) t (P.tilt t)) u
  refine (sub_le_iff_le_add'.mpr est).trans_eq ?_
  change (∫ z, sys.defect (P.energy t) z + loss z ∂probability (P.energy t)) + g.expense/2 = _
  rw [value]

lemma energyDelta_integrable (bf : G.bounds false c C F) (bh : G.bounds true c C H)
    (hc : 0 < c) (hC : 0 < C) (A : Frames b)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) :
    Integrable (energyDelta A F H) (probability (P.energy t)) := by
  have hp := probability_gibbs (P.regular ht)
  have := hp.1
  have second := gibbs_second (P.regular ht) hp
  have each {phys : Bool} {W : b.Space → ℝ} (bound : G.bounds phys c C W)
      (T : InputVec b →L[ℝ] b.Space) :
      Integrable (massive (W ∘ T) t) (probability (P.energy t)) := by
    obtain ⟨smooth,M,hess⟩ := Net.bounded bound hc hC T
    exact integrable_energy (massive_smooth smooth (M := M) (fun x v =>
      ⟨(mul_nonneg hc.le (G.gradient_nn _ _)).trans (hess x v).1, (hess x v).2⟩) ht) second
  refine ((each bf (flatten b).symm.toContinuousLinearMap).sub (each bh (axesBack A))).congr
    (.of_forall fun z => ?_)
  exact add_sub_add_right_eq_sub _ _ (t*‖z‖^2)

end Orient.Vib.Pinned.Net
