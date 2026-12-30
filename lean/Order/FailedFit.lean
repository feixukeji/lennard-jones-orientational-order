import Order.FitSuccess

/-! A single clean, densely occupied annulus suffices to witness
failure. The sample for the chart and the selected annulus are fixed
before the additional tests are chosen. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete

def failedFit (r : Run) (j : ℕ) (p : Period) (X : Cloud)
    (u : ℕ × Plane) (b : Record) (x : b.Space) :=
  ∃ z ∈ p.domain, sepDist p u.2 z < discRadius r.a u.1 ∧
    ∀ P, ringPatch r j p X u.1 u.2 P →
    Set.InjOn P ↑(extend (patch (r.a.R u.1) true)) →
    ¬fitTest r u.1 p u.2 z (cutSource r.a u.1 p b x P)

lemma fee_bound {r : Run} {p : Period} {j : ℕ} {b : Record} {x : b.Space} {Y : Cloud}
    {u : ℕ × Plane} {Z : Cloud} {t : ℝ} (cold : r.a.Cold) (res : Reserve r.a)
    (small : r.a.β*r.a.geometryBound⁻¹/4 * bandError r j p Z u < t + feeAt r j p b x Y u) :
    r.a.β*r.a.geometryBound⁻¹/4 * bandError r j p Z u < t + 5*r.a.c₂*r.a.β ∧
    (t ≤ 3*r.a.c₂*r.a.β → missing r j p b x Y u) := by
  have cp := cold.2.2.2.1
  have bp := cold.1
  have pos := zero_lt_one.trans_le res.geom
  rw [feeAt] at small
  split at small
  · exact ⟨small,fun _ => by assumption⟩
  have nn := mul_nonneg (by positivity : 0 ≤ r.a.β*r.a.geometryBound⁻¹/4) (band_nn r j p Z u)
  exact ⟨by linarith only [small,mul_pos cp bp],fun h => False.elim
    (by linarith only [small,nn,h])⟩

theorem failed_fit : Uniform D fun r B => ∀ j, r.Input j → ¬r.Rare j →
    ∃ p X, r.admissible j p X ∧ ∃ N, Hierarchy p (step r j) (active r j p X) N ∧
      ∃ u ∈ allRings r j p X N, ¬vacant r j p X u ∧
      let γ := precision r.a
      let b := B.encode γ j p X
      (∃ Q, OnPiece B r γ j p b Q ∧
        bandError r j p (b.placed p (∫ z, z ∂Q)) u < 20*r.a.geometryBound*r.a.c₂) ∧
      ∀ (ι : Type) [Fintype ι] (S : ι → Set b.Space), (∀ i, MeasurableSet (S i)) →
        (∀ x ∈ B.piece r γ j p b, ∃ i, x ∈ S i) →
        ∀ t : ι → ℝ, (∑ i, exp (-t i)) ≤ 1 →
        ∃ i Q, OnPiece B r γ j p b Q ∧ (∀ᵐ x ∂Q, x ∈ S i) ∧
          r.a.β*r.a.geometryBound⁻¹/4 * bandError r j p (b.placed p (∫ z, z ∂Q)) u <
            t i + 5*r.a.c₂*r.a.β ∧
          (t i ≤ 3*r.a.c₂*r.a.β → ∃ x ∈ S i, x ∈ B.piece r γ j p b ∧ failedFit r j p X u b x) := by
  intro w
  filter_upwards [light_sample w,fit_success w,reserve w] with a light success res
  intro num v cold U hu j inp bad
  obtain ⟨p,X,hx,N,net,u,mem,defic,dense,cheap⟩ := light num v cold U hu j inp bad
  refine ⟨p,X,hx,N,net,u,mem,dense,cheap,?_⟩
  intro ι _ S m cover t code
  obtain ⟨i,Q,onP,supp,x,mx,Y,hy,e,h⟩ := defic ι S m cover t code
  rw [ringLoss,ite_eq_right dense,add_zero] at h
  obtain ⟨bound,miss⟩ := fee_bound cold res h
  refine ⟨i,Q,onP,supp,bound,fun le => ⟨x,mx,⟨Y,hy,e⟩,?_⟩⟩
  obtain ⟨flag,fail⟩ := miss le
  obtain ⟨hij,hc⟩ := in_rings.mp mem
  unfold discSuccess at fail
  push Not at fail
  obtain ⟨z,hz,dist,low⟩ := fail
  exact ⟨z,hz,dist,fun P patch inj fit => low.not_ge (success num v cold U hu j inp p X hx
    N net u.1 hij u.2 hc Q onP x Y hy e flag z dist P patch inj fit)⟩

end Orient.Rec
