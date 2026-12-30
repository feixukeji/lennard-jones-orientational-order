import Order.FlowBootstrap
import Order.FlowExponent

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Thin

structure Disc where
  p : Period
  q : Period
  e : Plane ≃ᵢ Plane
  z : Plane
  R : ℝ
  S : ℝ
  nonneg : 0 ≤ R
  nested : R ≤ S
  left : 8*R ≤ p.L
  right : 8*S ≤ q.L

def weight (d : Disc) (x : Plane) :=
  1/(1+d.R-‖x-d.z‖)^4 + 1/(1+d.S-‖x-d.z‖)^4

def admissible (r : Run) (j : ℕ) (d : Disc) {k : ℕ}
    (x : Args k) (σ : Fin k → Bits) (o : Op k) :=
  (∀ i, x i ∈ Metric.closedBall d.z d.R) ∧
  (∀ i l, i ≠ l → r.a.η < ‖x i - x l‖) ∧
  SectorSpace.coloured r j σ ∧ (o.2 = none ∨ d.e = IsometryEquiv.refl Plane)

def difference (d : Disc) (V : Correction) {k : ℕ} (x : Args k) (σ : Fin k → Bits) (o : Op k) :=
  mixed [o] (sector d.p V σ) x Finset.univ -
    mixed [o] (sector d.q V σ) (d.e ∘ x) Finset.univ

def control (r : Run) (j : ℕ) (d : Disc) (V : Correction) (B : ℝ) :=
  ∀ k (x : Args k) (σ : Fin k → Bits) (o : Op k),
    admissible r j d x σ o → |difference d V x σ o| ≤ B * weight d (x o.1)

def slope (r : Run) (j : ℕ) :=
  r.a.C*r.a.δ j*r.B₀ j^2*(r.a.R j:ℝ)^8

def volumeSource (r : Run) (j : ℕ) :=
  ∀ d : Disc, r.a.radius j ≤ d.p.L → r.a.radius j ≤ d.q.L →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0:ℝ) 1,
      ∀ B : ℝ, 0 ≤ B → control r j d (r.flow j t) B →
      ∀ k (x : Args k) (σ : Fin k → Bits) (o : Op k), admissible r j d x σ o →
      ∀ sign : ℝ, |sign| = 1 →
        sign * difference d (rateField r j t) x σ o ≤
          K * (B * weight d (x o.1) - sign * difference d (r.flow j t) x σ o) +
          slope r j * (1+B) * weight d (x o.1)

end Orient.Evo.Volume
