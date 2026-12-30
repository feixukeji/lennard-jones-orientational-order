import Orient.Vib.Gra.Path

/-! Contract a finite family of reflected walks with the complete
coefficients. The coefficients are in the frame of the path shape; each
shape represents the average over the twelve choices of initial axes. -/
noncomputable section
open LJ LJ.Local Orient.Rigid Finset
namespace Orient.Vib

structure Route (b : Record) where
  n : ℕ
  spoke : ℕ → Fin 6
  omitPos : Finset (Spoke b)
  omitNeg : Finset (Spoke b)
  coeff : Plane

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ}

structure MovingFrame (f : Fans b p y l) where
  labels : Fans.Labels (b := b) (p := p) (y := y)
  angle : Fin b.free → ℝ
  twist : Spoke b → ℝ

namespace MovingFrame
variable {f : Fans b p y l} (g : MovingFrame f) (v : Route b)

def turn (v : Route b) (i : ℕ) := v.spoke (i+1)-v.spoke i

def path : PathData (Spoke b) where
  n := v.n
  d j := T (eu (v.spoke j))
  unit _ _ := unit_norm _
  α := f.alpha g.angle
  γ := f.gamma g.angle
  ω := g.twist
  perm := f.walk g.labels (turn v)

def reverse := f.walk g.labels (-turn v)

def dilation (v : Route b) :=
  inner ℝ v.coeff (∑ j ∈ range v.n, T (eu (v.spoke j)))

def paired :=
  (∑ e ∈ v.omitPosᶜ, (g.path v).offset e) +
    ∑ e ∈ v.omitNegᶜ, ((g.path v).mirror (g.reverse v)).offset e

def effect := l/12 * inner ℝ v.coeff (g.paired v)
def charge := |l/12| * ‖v.coeff‖ *
  ((g.path v).charge v.omitPos + (g.path v).charge v.omitNeg)

theorem path_energy :
    (g.path v).energy = spokeError f g.angle + ∑ e, g.twist e ^ 2 := by
  rw [← f.square_sum,PathData.energy,sum_add_distrib]
  rfl

theorem effect_bound :
    |g.effect v - l/6*dilation v*radialTotal f g.angle| ≤ g.charge v := by
  have h := (g.path v).reflected_bound (g.reverse v) v.omitPos v.omitNeg
  let z := (2*radialTotal f g.angle) • ∑ j ∈ range v.n, T (eu (v.spoke j))
  have eq : g.effect v - l/6*dilation v*radialTotal f g.angle =
      l/12*inner ℝ v.coeff (g.paired v-z) := by
    rw [inner_sub_right]
    unfold z effect dilation
    rw [real_inner_smul_right]
    ring
  rw [eq,abs_mul,charge,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  unfold z
  rw [← f.radial_sum]
  exact h

end MovingFrame

structure Expansion {f : Fans b p y l} (g : MovingFrame f) where
  count : ℕ
  route : Fin count → Route b

namespace Expansion
variable {f : Fans b p y l} {g : MovingFrame f} (e : Expansion g)

def value := ∑ i, g.effect (e.route i)
def slope := ∑ i, MovingFrame.dilation (e.route i)
def errorCost (s : ℝ) :=
  (∑ i, g.charge (e.route i)) +
    |l/6*(e.slope-s)*radialTotal f g.angle| +
    |l*s/6| * spokeError f g.angle

theorem bound (h : Occupied b p y l q f) (s : ℝ) :
    |e.value - l*s/2*(covered p l q (b.placed p y) b.K-b.free)| ≤ e.errorCost s := by
  have w := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) fun i _ => g.effect_bound (e.route i))
  rw [sum_sub_distrib,← sum_mul,← mul_sum] at w
  have u := mul_le_mul_of_nonneg_left (h.area g.angle) (abs_nonneg (l*s/6))
  rw [← abs_mul] at u
  let a := radialTotal f g.angle
  let A := covered p l q (b.placed p y) b.K
  have eq : e.value - l*s/2*(A-b.free) =
      (e.value - l/6*e.slope*a) + l/6*(e.slope-s)*a +
      l*s/6*(a-3*(A-b.free)) := by ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add w le_rfl)) u)

end Expansion
end Orient.Vib
