import Order.VolumeCompare
import Order.FlowNorm

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Thin

def common (a : Params) (j : ℕ) (d : Disc) :=
  Metric.closedBall d.z (d.R - 2 * nearRadius a j)

def cost (a : Params) (j : ℕ) (d : Disc) (u x : Plane) :=
  (if ‖x-u‖ ≤ nearRadius a j then weight d x else 0) +
    weight d u / (1+‖x-u‖)^6 + 1/(1+d.R)^6

def jumpGap (r : Run) (j : ℕ) (d : Disc) (t B sign : ℝ)
    {k : ℕ} (x : Args k) (σ : Fin k → Bits) (o : Op k) :=
  B * weight d (x o.1) - sign * difference d (r.flow j t) x σ o

def compareCharge (r : Run) (j : ℕ) (d : Disc) (t B sign : ℝ)
    {k : ℕ} (x : Args k) (σ : Fin k → Bits) (o : Op k) (u : Plane) :=
  jumpGap r j d t B sign x σ o +
    r.B₀ j^2 * (r.a.R j:ℝ)^8 * (1+B) * cost r.a j d u (x o.1)

def centreSource (r : Run) (j : ℕ) (P : ℝ) :=
  ∀ d : Disc, r.a.radius j ≤ d.p.L → r.a.radius j ≤ d.q.L →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ B : ℝ, 0 ≤ B → control r j d (r.flow j t) B →
      ∀ k (x : Args k) (σ : Fin k → Bits) (o : Op k), admissible r j d x σ o →
      ∀ sign : ℝ, |sign| = 1 → ∀ u ∈ common r.a j d,
        sign * (Flow.atCentre r j d.p t x σ [o] (d.p.wrap u) -
          Flow.atCentre r j d.q t (d.e ∘ x) σ [o] (d.q.wrap (d.e u))) ≤
          P * (Flow.factor r.a)^6 * r.a.δ j * compareCharge r j d t B sign x σ o u

end Orient.Evo.Volume
