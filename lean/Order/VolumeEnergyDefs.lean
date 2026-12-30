import Order.VolumeSourceDefs
import Order.VolumeSceneDefs

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Thin Swap.End

def alignedChange (r : Run) (j : ℕ) (d : Disc) (u : Plane) {k : ℕ}
    (x : Args k) (σ : Fin k → Bits) (I J : Finset (Fin k)) (A : Cloud) :=
  J ⊆ I ∧ (∀ i ∈ I \ J, ‖x i-u‖ ≤ 2*K₀ r.a*r.a.R j) ∧
  (∀ a ∈ A, ‖a.1-u‖ ≤ 2*K₀ r.a*r.a.R j) ∧
  (∀ a ∈ A, ∀ i ∈ a.2, i ≤ r.a.topBit j) ∧
  (∀ a ∈ A, a.1 ∈ Metric.closedBall d.z d.R) ∧
  separated none r.a.η ((J.image fun i => (x i,σ i)) ∪ A) ∧
  Disjoint (J.image fun i => (x i,σ i)) A

def volumeEnergy (r : Run) (j : ℕ) :=
  ∀ d : Disc, r.a.radius j ≤ d.p.L → r.a.radius j ≤ d.q.L →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ B : ℝ, 0 ≤ B → control r j d (r.flow j t) B →
    ∀ k (x : Args k) (σ : Fin k → Bits) (o : Op k), admissible r j d x σ o →
    ∀ u ∈ common r.a j d, ∀ I J F A, alignedChange r j d u x σ I J A →
      let H := Flow.changeLog r j d.p t σ I J F (down d.p A)
      let G := Flow.changeLog r j d.q t σ I J F (down d.q (act d.e A))
      let y := d.e ∘ x
      let V := r.B₀ j
      let R := (r.a.R j:ℝ)
      let P := Flow.factor r.a
      (∀ T, |H x T-G y T| ≤ P * V * R^2 * (1+B) * weight d u) ∧
      (I = Finset.univ → (o.2 = none → o.1 ∈ F) →
        let h := mixed [o] H x Finset.univ
        let g := mixed [o] G y Finset.univ
        (|h| ≤ P*V ∧ |g| ≤ P*V) ∧
        |h-g| ≤ P * V * (1+B) * weight d (x o.1) ∧
        (nearRadius r.a j < ‖x o.1-u‖ →
          |g| ≤ P * V * R^2 / (1+‖x o.1-u‖)^6 ∧
          ∀ sign : ℝ, |sign| = 1 →
          sign*(h-g) ≤ jumpGap r j d t B sign x σ o + P * V * R^2 / (1+d.R)^6))

end Orient.Evo.Volume
