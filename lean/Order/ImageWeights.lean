import Order.Disc
import Order.EdgeFactors
import Order.ImageTail

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Thin.Cluster
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

def edgeMultiplier (w : Window) (β : ℝ) (p : Period) (y : ι → Plane) (e : ι × ι) :=
  Real.exp (β/2 * images w p (y e.1-y e.2))

def fieldMultiplier (w : Window) (β : ℝ) (p : Period) (y : ι → Plane) : SectorFn k :=
  fun x A => Real.exp (β * ∑ i, ∑ j ∈ A, images w p (x j-y i))

def rankFamily (w : Window) (β η : ℝ) (p : Period) (y : ι → Plane) (m : ℕ)
    (i : ι) : Family (Fin k ⊕ ι) (Fin (m+1)) k :=
  fun t x A => activity w β η p x A (p.fold ∘ y) i t

def imageTensor (w : Window) (β μ η : ℝ) (p : Period) (y : ι → Plane)
    (m : ℕ) (a : ι) (x : Args k) (A : Finset (Fin k)) :=
  fieldMultiplier w β p y x A *
    tensor (discount (edgeMultiplier w β p y) univ (gasWeight w β μ p (p.fold ∘ y))) a
      (rankFamily w β η p y m) x A

def ImageEstimate (w : Window) (C : ℝ) :=
  ∀ p : Period, 4 < p.L → ∀ x : Plane, ‖x‖ ≤ p.L/2 →
      images w p x ≤ 0 ∧ |images w p x| ≤ C / p.L^6 ∧
      ∀ y : Plane, ‖y‖ ≤ p.L/2 →
        |images w p x - images w p y| ≤ C / p.L^6 * ‖x-y‖

end Orient.Thin.Cluster
