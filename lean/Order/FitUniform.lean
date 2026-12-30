import Order.ReadingLimit
import Order.AnchorRing
import Order.AnchorTuning

noncomputable section
open LJ Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

theorem fit_uniform (K : ℝ) (hk : 0 < K) : Uniform D fun r B => ∀ j, r.Input j →
    ∀ p X, r.admissible j p X → ∀ N, Hierarchy p (step r j) (active r j p X) N →
    ∀ u ∈ allRings r j p X N,
    let b := B.encode (precision r.a) j p X
    ∀ P, ringPatch r j p X u.1 u.2 P → anchor r.a u.1 u.2 P →
      Set.InjOn P ↑(extend (patch (r.a.R u.1) true)) →
    ∀ A : Finset Lattice, A.Nonempty → ∀ θ, ∀ x ∈ B.piece r (precision r.a) j p b,
      readings r.a u.1 (residual p b P A θ (r.spacing u.1) x) (K*r.a.lam) →
      ¬failedFit r j p X u b x := by
  intro w
  filter_upwards [large_R w,anchor_tuning w K hk,trial_scale w K hk,strip_positive w,
    Vib.free_uniform w,discrete w,exit_tuning w,Fibre.interior Rigid.charts w,
    position_tuning w,fibre_geometry w] with a large gap trial strip fe disc tune int dist geo
  intro num v cold U hu j inp p X hx N net u mem b P h loc inj A ha θ x mx test
  let r := run a U
  let γ := precision a
  have sp := (fe num v cold U hu j inp).2
  have R : Fibre.Ready r j := ⟨v,sp,int,rfl,rfl⟩
  obtain ⟨hij,_⟩ := in_rings.mp mem
  have pin := centre_fixed hx net mem
  have src := disc num v cold U hu j sp γ p X hx
  have rel := (geo num v cold U hu j sp γ p X hx).1 x mx
  have origin := anchor_distance (r := r) (b := b) v large hx pin src rel h loc
    (gap u.1).1 (gap u.1).2 test
  have t := (sp.1 u.1 hij.le).1
  obtain ⟨e1,e2⟩ := trial.2 _ t u.1
  exact recenter_fit R large hx hij tune.1 (tune.2.1 _ (sp.1 j le_rfl).1)
    (fixed_domain hx pin) hk trial.1 e1 e2 ((dist _ t).2 u.1) (strip num u.1) h inj ha origin test

end Orient.Rec
