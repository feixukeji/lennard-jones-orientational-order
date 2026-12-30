import Order.VolumeProductRule
import Order.VolumeProductCost

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Thin

theorem branch_product {r : Run} {j k : ℕ} {d : Disc} {t B sign : ℝ} {u : Plane}
    {x : Args k} {σ : Fin k → Bits} {o : Op k} {l : List (Op k)}
    {f f' H G : SectorFn k} {g g' : Args k → ℝ} {W W' : ℝ}
    {s : ℝ} (rn : 1 ≤ (r.a.R j:ℝ)) (bn : 1 ≤ r.B₀ j) (b0 : 0 ≤ B) (hs : |s| = 1)
    (agree : l = [o] → s = sign)
    (gap : 0 ≤ jumpGap r j d t B sign x σ o) (hu : u ∈ common r.a j d)
    (hx : x o.1 ∈ Metric.closedBall d.z d.R)
    (word : l = [o] ∨ l = [] ∧ ‖x o.1-u‖ ≤ nearRadius r.a j)
    (left : activeBranch o x f g H W) (right : activeBranch o (d.e ∘ x) f' g' G W')
    (match₀ : g x = g' (d.e ∘ x))
    (match₁ : mixed [o] (fun y _ => g y) x Finset.univ =
      mixed [o] (fun y _ => g' y) (d.e ∘ x) Finset.univ)
    (flat : nearRadius r.a j < ‖x o.1-u‖ →
      mixed [o] (fun y _ => g y) x Finset.univ = 0)
    (exponents :
      let y := d.e ∘ x
      let V := r.B₀ j
      let R := (r.a.R j:ℝ)
      let P := Flow.factor r.a
      (∀ T, |H x T-G y T| ≤ P * V * R^2 * (1+B) * weight d u) ∧
      (l = [o] →
        let h := mixed [o] H x Finset.univ
        let g := mixed [o] G y Finset.univ
        (|h| ≤ P*V ∧ |g| ≤ P*V) ∧
        |h-g| ≤ P * V * (1+B) * weight d (x o.1) ∧
        (nearRadius r.a j < ‖x o.1-u‖ →
          |g| ≤ P * V * R^2 / (1+‖x o.1-u‖)^6 ∧
          ∀ s : ℝ, |s| = 1 →
          s*(h-g) ≤ jumpGap r j d t B s x σ o + P * V * R^2 / (1+d.R)^6))) :
    s * (mixed l f x Finset.univ - mixed l f' (d.e ∘ x) Finset.univ) ≤
      32 * (Flow.factor r.a)^6 * (W+W') * compareCharge r j d t B sign x σ o u := by
  let y := d.e ∘ x
  let D := Flow.factor r.a * r.B₀ j * (r.a.R j:ℝ)^2 * (1+B) * weight d u
  let L := (Flow.factor r.a)^6 * compareCharge r j d t B sign x σ o u
  obtain ⟨ln, small, pay⟩ := Product.costs rn bn b0 hs gap hu hx
  change 0 ≤ L at ln
  change ‖x o.1-u‖ ≤ nearRadius r.a j → D ≤ 6*L at small
  obtain ⟨close, step⟩ := exponents
  change ∀ T, |H x T - G y T| ≤ D at close
  rw [show 32 * (Flow.factor r.a)^6 * (W+W') * compareCharge r j d t B sign x σ o u =
    32 * (W+W') * L by unfold L; ring]
  rcases word with full | ⟨empty, near⟩
  · have same := agree full
    obtain ⟨⟨_, size⟩, diff, far⟩ := step full
    have paid := pay _ _ size diff (fun large =>
      ⟨(far large).1, by rw [← same]; exact (far large).2 s hs⟩)
    obtain ⟨a, b, ab, wa, wb, ma, mb, eq⟩ :=
      Product.representation left right match₀ match₁ close
    rw [full, eq]
    refine Product.product_bound hs left.1 ab wa wb ma mb ln paid.1 paid.2 ?_
    exact (le_or_gt ‖x o.1-u‖ (nearRadius r.a j)).imp small flat
  have wb : |g x| * Real.exp (G y Finset.univ) ≤ W' := by
    rw [match₀]
    exact right.2.2.2.2.1 _
  have sum := add_nonneg left.nonneg right.nonneg
  rw [empty, mixed, mixed, left.2.2.2.1.self_of_nhds, right.2.2.2.1.self_of_nhds, ← match₀]
  refine (Product.change_bound hs (close Finset.univ) (left.2.2.2.2.1 _) wb).trans ?_
  exact (mul_le_mul_of_nonneg_left (small near) sum).trans (by linarith only [mul_nonneg sum ln])

end Orient.Evo.Volume
