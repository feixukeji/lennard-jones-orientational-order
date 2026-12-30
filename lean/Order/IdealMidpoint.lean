import Order.IdealConvex
import Order.IdealMetric
import Orient.Swap.Str.Selection
import Orient.Vib.Mod.Dual

noncomputable section
open LJ Real Finset
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

def singleRate (a : Params) (c : ℝ) {M k : ℕ} (i : Vib.Mod.Idx M k) :=
  c*a.b^2*a.β*2^i.2.1.val/256

def fullEnergy (a : Params) (U : Correction) (k : ℕ) (l : ℝ) (R : ℕ) {M : ℕ} (u : Field M) :=
  (convexEnergy a U k l M u).toReal + pinEnergy R u

variable {M k : ℕ} {a : Params} {U : Correction} {l c C : ℝ} {u v : Field M}

lemma full_midpoint (p : Vib.Mod.Valid a U l c C M) (hu : clearField a k u)
    (hv : clearField a k v) (R : ℕ) :
    let K := fullEnergy a U k l R (M := M)
    K (halfField u v) ≤ (K u+K v)/2-curvature c/8*idealMetric R (u-v) := by
  intro K
  have mid := block_midpoint p hu hv R univ
  rw [block_full p (hu.midpoint hv).1,block_full p hu,block_full p hv] at mid
  refine mid.trans (sub_le_sub le_rfl ?_)
  have pin : curvature c ≤ 1 := min_le_left _ _
  have edge : curvature c ≤ c/24 := min_le_right _ _
  unfold idealMetric
  linarith only [mul_le_mul_of_nonneg_right pin (sq_nonneg ‖Vib.mean (pinSet R M) (u-v)‖),
    mul_le_mul_of_nonneg_right edge (Vib.Mod.edges_nn (u-v))]

lemma remove_midpoint (p : Vib.Mod.Valid a U l c C M) (hu : clearField a k u)
    (hv : clearField a k v) (R : ℕ) (i : Vib.Mod.Idx M k) (size : 8*2^k ≤ M) :
    let K := fun x => fullEnergy a U k l R x - wallCost a i x
    K (halfField u v) ≤ (K u+K v)/2 -
      singleRate a c i * ‖Vib.Mod.argument a i u - Vib.Mod.argument a i v‖^2 := by
  intro K
  have drop {x : Field M} (hx : clearField a k x) :
      blockEnergy a U l R (univ.erase i) x = K x := by
    unfold K fullEnergy
    rw [← block_full p hx R,eq_sub_iff_add_eq]
    unfold blockEnergy
    rw [add_assoc,sum_erase_add _ _ (mem_univ i)]
  have mid := block_midpoint p hu hv R (univ.erase i)
  rw [drop (hu.midpoint hv).1,drop hu,drop hv] at mid
  refine mid.trans (sub_le_sub le_rfl ?_)
  have bound : 8*2^i.2.1.val ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt_succ i.2.1.isLt))).trans size
  have hb := p.base
  have hβ := p.margin.beta
  have hc := p.forms.lo
  have dual := Vib.Mod.wall_dual hb hβ bound (u-v) i.1 i.2.2
  rw [← map_sub]
  refine (mul_le_mul_of_nonneg_left dual
    (show 0 ≤ singleRate a c i by unfold singleRate; positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num))
  unfold singleRate
  field_simp
  ring

end Orient.Swap.Str
