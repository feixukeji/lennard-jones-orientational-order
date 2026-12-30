import LJ.Pair

/-!
# The auxiliary data required by the energy theorems

`AuxData` is what `EnergyBound` and `PeriodicUniqueness` need: the sharp auxiliary pair (`main`)
and a second radial pair (`dens`) used to determine the density of an energy minimiser.
`LJ/Certificate.lean` constructs it from the two numerical statements.
-/

namespace LJ

open OAI.SharpPlanar (Node)

structure AuxData where
  main : RadialPair
  dens : RadialPair
  /-- `h ≤ V`. -/
  le_W : ∀ s, 0 < s → main.f s ≤ W s
  /-- Contact only at interpolation nodes. -/
  eq_W : ∀ s, 0 < s → main.f s = W s → ∃ n : Node, s = (n.val : ℝ)
  /-- `ĥ ≥ 0`. -/
  g_nonneg : ∀ y, 0 ≤ y → 0 ≤ main.g y
  /-- Zeros of `ĥ` away from the origin are interpolation nodes. -/
  g_zero : ∀ y, 0 < y → main.g y = 0 → ∃ n : Node, y = (n.val : ℝ)
  /-- `ĥ > 0` near the origin. -/
  g_pos_small : ∀ y, 0 < y → y < 1 → 0 < main.g y
  /-- `h(0) = -2 e_tri`. -/
  f_zero : main.f 0 = -2 * eTri
  /-- `ĥ(0) = 0`. -/
  g_zero_zero : main.g 0 = 0
  dens_f : ∀ n : Node, dens.f (n.val : ℝ) = 0
  dens_g : ∀ n : Node, dens.g (n.val : ℝ) = 0
  dens_zero : dens.f 0 = dens.g 0
  dens_ne : dens.g 0 ≠ 0

end LJ
