import Order.TestMotion
import Order.TestLengths
import Orient.Rec.Fibre.Borel

noncomputable section
open LJ LJ.Local Real Finset MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete

abbrev Outcome (a : Params) (i : ℕ) := Option (↥(windows a i) × Fin 2 × Bool)

def priceRead (a : Params) (i : ℕ) : Outcome a i → ℝ
  | none => 2
  | some d => readCost (a.R i) d.1.val.2

def readSet (a : Params) (i : ℕ) (p : Period) (b : Record) (P : Patch)
    (A : Finset Lattice) (θ l e : ℝ) : Outcome a i → Set b.Space
  | none => {x | readings a i (residual p b P A θ l x) e}
  | some d =>
    {x | e*(relativeSize (a.R i) d.1.val.2)^(1/8:ℝ)/2 ≤
      let z := mean d.1.val.1 (residual p b P A θ l x) d.2.1
      if d.2.2 then z else -z}

variable {a : Params} {i : ℕ} {p : Period} {b : Record} {P : Patch}
    {A : Finset Lattice} {θ l e : ℝ}

theorem read_meas (d : Outcome a i) : MeasurableSet (readSet a i p b P A θ l e d) := by
  have meas (D : Finset Lattice) :
      Measurable (fun x : b.Space => mean D (residual p b P A θ l x)) :=
    (residual_mean (p := p) (b := b) (P := P) (A := A) (θ := θ) (l := l) D).1
  rcases d with _ | ⟨u,j,s⟩
  · simp only [readSet,readings]
    apply Fibre.Event.all
    intro m
    exact (Fibre.Event.const _).imp (measurableSet_le (meas m.1).norm measurable_const)
  · have coord : Measurable (fun x : b.Space => mean u.val.1 (residual p b P A θ l x) j) :=
      (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).continuous.measurable.comp (meas u.val.1)
    cases s
    · exact measurableSet_le measurable_const coord.neg
    · exact measurableSet_le measurable_const coord

theorem read_cover (hr : 64 ≤ a.R i) (he : 0 < e)
    (meshPos : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k)
    (x : b.Space) : ∃ d, x ∈ readSet a i p b P A θ l e d := by
  by_cases h : readings a i (residual p b P A θ l x) e
  · exact ⟨none,h⟩
  unfold readings at h
  push Not at h
  obtain ⟨u,hu,bad⟩ := h
  obtain ⟨pos,le,_⟩ := window_range hr meshPos hu
  have size := (read_weight pos le).1
  obtain ⟨j,s,hit⟩ := signed_component bad (mul_pos he (Real.rpow_pos_of_pos size _))
  exact ⟨some (⟨u,hu⟩,j,s),hit.le⟩

theorem read_average (d : ↥(windows a i) × Fin 2 × Bool)
    (Q : Measure b.Space) [IsProbabilityMeasure Q] (m : Integrable id Q)
    (h : ∀ᵐ x ∂Q, x ∈ readSet a i p b P A θ l e (some d)) :
    e*(relativeSize (a.R i) d.1.val.2)^(1/8:ℝ)/2 ≤
      ‖mean d.1.val.1 (residual p b P A θ l (∫ x, x ∂Q))‖ := by
  rcases d with ⟨u,j,s⟩
  let y := ∫ x : b.Space, x ∂Q
  let f (x : b.Space) := mean u.val.1 (residual p b P A θ l x)
  have avg : Fibre.Avg Q y f :=
    (residual_mean (p := p) (P := P) (A := A) (θ := θ) (l := l) u.val.1).2 Q inferInstance m
  have coord : Fibre.Avg Q y (fun x => f x j) := avg.map (EuclideanSpace.proj j)
  have signed : Fibre.Avg Q y (fun x => if s then f x j else -f x j) := by
    cases s
    · exact coord.neg
    · exact coord
  refine le_trans ((signed_average (a := e*(relativeSize (a.R i) u.val.2)^(1/8:ℝ)/2)
    signed.1 h).trans_eq signed.2) ?_
  have bound : |f y j| ≤ ‖f y‖ := PiLp.norm_apply_le (f y) j
  split
  · exact (le_abs_self _).trans bound
  · exact (neg_le_abs _).trans bound

end Orient.Rec
