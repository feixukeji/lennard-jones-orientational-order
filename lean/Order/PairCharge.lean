import Order.DeepPairSum
import Order.ShallowCard

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma charge_offset (hl : 0 < l) (hi : l ≤ 1) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (card : (b.placed p y).card = b.fixed+b.free)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (θ : G.Angles) {v : Lattice} (hv : v ≠ 0) (I : Finset G.Sites) :
    (∑ s ∈ I, G.pairCharge θ s v) ≤
      1000000000 * ‖pt v‖^4 * (G.rotationCost θ + b.fixed) := by
  let D := I.filter fun s => G.pairDeep s v
  let S := I.filter fun s => ¬G.pairDeep s v ∧ G.touches s v
  have split : (∑ s ∈ I, G.pairCharge θ s v) =
      (∑ s ∈ D, G.patchBill θ s (hex v)) + ∑ _s ∈ S, ‖pt v‖^2 := by
    unfold D S
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : G.pairDeep s v <;> simp [pairCharge,h]
  have deep := G.pair_patch_sum hl hi hq tc fixed pin θ hv D (fun _ hs => (mem_filter.mp hs).2)
  have near := G.shallow_spokes hl hq card pin fixed hv S
    (fun _ hs => (mem_filter.mp hs).2.1) (fun _ hs => (mem_filter.mp hs).2.2)
  rw [split,sum_const,nsmul_eq_mul,mul_add]
  refine add_le_add (deep.trans ?_) ((mul_le_mul_of_nonneg_right near (sq_nonneg _)).trans ?_)
  · have one : 1 ≤ ‖pt v‖ := Mod.tri_le hv 1
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
      (pow_le_pow_right₀ one (by decide : 3 ≤ 4)) (by positivity) (by norm_num))
      (G.rotationCost_nn θ)
  linarith only [show 0 ≤ ‖pt v‖^4 * b.fixed by positivity]

end Orient.Vib.Pinned.Net
