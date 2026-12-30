import Order.TransportRoute
import Order.StaticDerivative

noncomputable section
open LJ hiding phi
open LJ.Local Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib
open Concrete

theorem aligned_list {b : Record} {p : Period} {y : b.Space} {l u η L R : ℝ} {i : Fin b.free}
    {c : AtRoot p b y l u i} {f : Fans b p y l} (d : DiscFrame c f) (g : MovingFrame f)
    (hl : 0 < l) (hu : 0 < u) (tw : g.twist = f.rotation g.angle) (a : Fin 6) (s : Bool)
    {U : Correction} (h : Regular η L U) (he : 0 ≤ η) (gap : η < l) (k : ℕ)
    (v : Lattice → Route b) (lengths : ∀ z ∈ offsets R, ((v z).n:ℝ) ≤ 3/5*u)
    (ends : ∀ z ∈ offsets R, (v z).position (v z).n = z)
    (weights : ∀ z ∈ offsets R, (v z).coeff = staticCoeff U l k (offsets R) z) :
    ∑ z ∈ offsets R, l*⟪(v z).coeff,
      (g.oriented (v z) s).offset (d.initial (v z) a s)⟫ =
    ∑ z ∈ offsets R, ⟪staticCoeff U l k (offsets R) z,
      c.reference (d.axes g.angle 0) z-triPoint l z⟫ := by
  let T := symmetry a s
  conv_rhs => arg 1; rw [← T.offsets_image R]
  rw [sum_image T.σ.injective.injOn]
  refine sum_congr rfl fun z hz => ?_
  have off : l • T.Q ((g.oriented (v z) s).offset (d.initial (v z) a s)) =
      c.reference (d.axes g.angle 0) (T.σ z) - triPoint l (T.σ z) := by
    have e := d.actual_offset g (v z) a s hl hu tw (lengths z hz)
    dsimp only at e
    rw [ends z hz] at e
    exact e
  rw [weights z hz, static_symmetry h he gap k R T z hz, ← off, real_inner_smul_right,
    T.Q.inner_map_map]

end Orient.Vib
