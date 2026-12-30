import Order.TestWindows
import Order.ForwardMean
import Orient.Rec.Fibre.Affine

noncomputable section
open LJ LJ.Local Real Finset MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code

def movingPatch (p : Period) (b : Record) (P : Patch) (x : b.Space) :=
  moved p b x ∘ P

def fittedOrigin (p : Period) (b : Record) (P : Patch) (A : Finset Lattice)
    (θ l : ℝ) (x : b.Space) :=
  mean A (movingPatch p b P x - idealMotion 0 θ l)

def residual (p : Period) (b : Record) (P : Patch) (A : Finset Lattice)
    (θ l : ℝ) (x : b.Space) :=
  movingPatch p b P x - idealMotion (fittedOrigin p b P A θ l x) θ l

theorem residual_mean {p : Period} {b : Record} {P : Patch} {A : Finset Lattice}
    {θ l : ℝ} (D : Finset Lattice) :
    let f := fun x => mean D (residual p b P A θ l x)
    Measurable f ∧ ∀ Q : Measure b.Space, IsProbabilityMeasure Q → Integrable id Q →
      Fibre.Avg Q (∫ x, x ∂Q) f := by
  intro f
  constructor
  · have site (u : Lattice) : Measurable fun x => movingPatch p b P x u := by
      simp only [movingPatch,Function.comp_apply,moved]
      split
      · exact measurable_const.add ((measurable_pi_apply _).sub_const _)
      exact measurable_const
    have meanM (S : Finset Lattice) (G : b.Space → Patch)
        (m : ∀ u, Measurable fun x => G x u) : Measurable fun x => mean S (G x) :=
      (Finset.measurable_sum S (f := fun u x => G x u) (fun u _ => m u)).const_smul (S.card:ℝ)⁻¹
    have origin : Measurable (fittedOrigin p b P A θ l) :=
      meanM A (fun x => movingPatch p b P x - idealMotion 0 θ l)
        fun u => (site u).sub_const (idealMotion 0 θ l u)
    exact meanM D (residual p b P A θ l) fun u =>
      (site u).sub (origin.add_const (rotP θ (triPoint l u)))
  intro Q hQ hi
  have site := Fibre.Avg.placed (b := b) hi p P
  have origin : Fibre.Avg Q (∫ x, x ∂Q) (fittedOrigin p b P A θ l) := by
    unfold fittedOrigin mean
    apply Fibre.Avg.smul
    apply Fibre.Avg.sum
    intro u _
    exact (site u).sub (Fibre.Avg.const (idealMotion 0 θ l u))
  unfold f mean
  apply Fibre.Avg.smul
  apply Fibre.Avg.sum
  intro u _
  exact (site u).sub (origin.add (Fibre.Avg.const (rotP θ (triPoint l u))))

theorem residual_shift {p : Period} {b : Record} {P : Patch} {A : Finset Lattice}
    {θ l : ℝ} (ha : A.Nonempty) (x : b.Space) (v : Lattice) :
    let W := fun u => P u + p.shift v
    fittedOrigin p b W A θ l x = fittedOrigin p b P A θ l x + p.shift v ∧
      residual p b W A θ l x = residual p b P A θ l x := by
  intro W
  have shift (u : Lattice) : movingPatch p b W x u = movingPatch p b P x u + p.shift v :=
    Fibre.shift_moved p b x (P u) v
  have origin : fittedOrigin p b W A θ l x = fittedOrigin p b P A θ l x + p.shift v := by
    have nz : (A.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ha)).ne'
    simp only [fittedOrigin,mean,Pi.sub_apply,shift,add_sub_right_comm _ (p.shift v)]
    rw [sum_add_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_add,inv_smul_smul₀ nz]
  refine ⟨origin,?_⟩
  funext u
  simp only [residual,Pi.sub_apply,shift,idealMotion,origin]
  abel

end Orient.Rec
