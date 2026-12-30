import Order.MassLength

/-! Only the upper bound on the graph pressure is used. Below the
crossover a bound proportional to the inverse of the mass times the
side length is integrable, so a family of parallel rays suffices. -/
noncomputable section
open LJ Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l c C t : ℝ} {F : b.Space → ℝ}
  {a : Params} {G : Net b p y l a.analytic} {m : ℕ} {I : Finset (TestIndex b m)}
  {s : G.Sites} {n M N r : ℕ}

theorem mean_dual (hl : 0 < l) (hp : p.L = M*l) (hm : 0 < M)
    (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free)
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : startMass M ≤ t) (small : √(2*t) ≤ 1)
    (hr : 0 < r) (fit : 2*r ≤ N) (openP : G.openAt s N)
    (z v : InputVec b) :
    ‖Concrete.mean (Block.square r) (G.readPatch s ((flatten b).symm v))‖^2 ≤
      meanCost c/(√(2*t)*r) * Mod.D₂ (P.energy t) z v v := by
  let u := (flatten b).symm v
  let S := Block.square r
  let X := G.readPatch s u
  have pt : 0 < t := lt_of_lt_of_le (by unfold startMass; positivity) ht
  have rp : (1:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨H,hh,le,lo,hi⟩ := mass_length hm ht small
  obtain ⟨J,near,read⟩ := G.patch_labels hl hr fit openP
  have span : (H:ℝ)*l ≤ p.L := hp.symm ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hl.le
  have start := G.parallel_lines hl hq tc buf ok card rp hh span near false v
  have mean : (r:ℝ)^2 * ‖Concrete.mean S X‖^2 ≤ ∑ i ∈ J, ‖u i‖^2 := by
    have h := Swap.Str.mean_square (Block.square r) X
    rw [Block.square_card,Nat.cast_pow] at h
    exact h.trans_eq (read u)
  have raw := (mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg (α := ℝ) H)).trans start
  refine (ray_normalize hc (zero_lt_one.trans_le rp) pt rfl (Nat.cast_pos.mpr hh)
    lo hi (sq_nonneg _) (sq_nonneg _) (G.gradient_nn false u) raw).trans ?_
  exact mul_le_mul_of_nonneg_left (lattice_lower bound hc hC P pt z v)
    (div_nonneg (meanCost_pos hc).le (by positivity))

end Orient.Vib.Pinned.Net
