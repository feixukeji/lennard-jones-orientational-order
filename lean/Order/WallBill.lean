import Order.ScaledInput
import Order.AffineWall

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Vib.Pinned
open FinVol

variable {b : Record} {Q : Measure b.Space} {β : ℝ}
  {L : List (b.Space → ℝ≥0∞)} {A : Frames b}
  (W : WallList b L A β Q) (skip : Finset (Fin L.length)) (n : ℕ)

lemma bills_smooth :
    let h := fun x => ∑ i, billAt W skip n i x
    ContDiff ℝ 2 h ∧ ∃ M : ℝ, ∀ x v, Mod.D₂ h x v v ∈ Set.Icc 0 (M*‖v‖^2) := by
  intro h
  have one (i) : ContDiff ℝ 2 (billAt W skip n i) ∧
      ∃ M : ℝ, ∀ x v, Mod.D₂ (billAt W skip n i) x v v ∈ Set.Icc 0 (M*‖v‖^2) := by
    unfold billAt
    by_cases m : i ∈ skip
    · simp only [ite_eq_left m]
      refine ⟨contDiff_const,0,fun x v => ?_⟩
      simp [Mod.D₂]
    simpa only [ite_eq_right m] using
      affine_penalty n (W i).base (W i).actual
  choose M bound using fun i => (one i).2
  have smooth (i) (_ : i ∈ univ) := (one i).1
  refine ⟨ContDiff.sum smooth,∑ i, M i,fun x v => ?_⟩
  unfold h
  rw [Mod.hess_sum _ _ smooth,sum_mul]
  exact ⟨sum_nonneg fun i _ => (bound i x v).1,sum_le_sum fun i _ => (bound i x v).2⟩

lemma bill_sum_eq (x : InputVec b) :
    ∑ i, billAt W skip n i x =
      ∑ i ∈ skipᶜ, Mod.penalty (Radial.join n) ((W i).base + (W i).actual x) := by
  rw [show skipᶜ = univ.filter fun i => i ∉ skip by ext; simp,sum_filter]
  simp [billAt]

def moving (n : ℕ) (b : Vec 4) {d : ℕ} (A J : Vec d →L[ℝ] Vec 4) : MovingWall d where
  ψ := Mod.penalty (Radial.join n)
  L := J
  E := A-J
  b := b
  tangent := penalty_tangent n

lemma charge_eq (i : Fin L.length) (J : InputVec b →L[ℝ] Vec 4) (x : InputVec b) :
    (moving n (W i).base (W i).actual J).charge x =
      Mod.penalty (Radial.join n) ((W i).base+(W i).actual x) := by
  simp [MovingWall.charge,moving]

end Orient.Vib.Pinned
