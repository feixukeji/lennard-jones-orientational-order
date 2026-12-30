import Orient.Rigid.Charts

noncomputable section
open LJ Metric Set
namespace Orient.Rigid

def Field (q : ℝ) (S : Set Plane) (z : Plane) (u : ℝ) (g : Plane → Patch) :=
  SectionOn z (3*u) (1/100) (Patch.Valid q S) (fun _ A _ B => Patch.Match q A B) (g z) g

def Safe (q : ℝ) (S : Set Plane) (z : Plane) (u : ℝ) :=
  ∀ x ∈ S ∩ closedBall z (4*u), Good 1 q S x

end Orient.Rigid
