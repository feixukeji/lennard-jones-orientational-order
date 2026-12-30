import Order.OffsetAxes
import Order.NetArea

/-! A displacement sum in the balanced frame. This estimate applies to
each offset separately; in particular it does not require the derivative
of a list to be reflection invariant. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

def areaSlope (b : Record) (p : Period) (y : b.Space) (l q : ℝ) :=
  3*l*(covered p l q (b.placed p y) b.K - b.free)

lemma bulk_offset (hl : 0 < l) (hi : l ≤ 1) (hq : a.analytic ≤ 1/100) (buf : 2 ≤ a.buffer)
    (ok : Buffered a p b y l) (card : (b.placed p y).card = b.fixed+b.free)
    (fixed : b.K = univ.image (fun i => p.wrap (b.pin i))) (pin : b.K.Nonempty)
    {θ : G.Angles} (bal : G.balanced θ) {A T : ℝ} (ha : 0 ≤ A) (ht : 1 ≤ T)
    (I : Finset G.Sites) (miss : (Iᶜ.card:ℝ) ≤ A*T^2*b.depth p l y)
    {v : Lattice} (hv : (hex v:ℝ) ≤ 4*T) :
    ‖(∑ s ∈ I, G.chartError θ s v) - areaSlope b p y l a.analytic • pt v‖ ≤
      (5000+12*A)*T^3*(G.rotationCost θ + b.depth p l y) := by
  let D := G.rotationCost θ + b.depth p l y
  let h := (hex v:ℝ)
  have hp : 0 ≤ h := Nat.cast_nonneg _
  have tp := zero_lt_one.trans_le ht
  have f : (b.fixed:ℝ) ≤ b.depth p l y :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  have dn : 0 ≤ b.depth p l y := (Nat.cast_nonneg _).trans f
  have dd : b.depth p l y ≤ D := le_add_of_nonneg_left (G.rotationCost_nn θ)
  have d0 := dn.trans dd
  have spin := G.totalTwist_nn θ
  have err : 0 ≤ spokeError G.fans θ := by
    rw [← G.fans.mismatch_sum]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have fees : 2*G.totalTwist θ + 24*b.depth p l y ≤ 24*D ∧
      2*spokeError G.fans θ + 6*b.fixed ≤ 6*D := by
    unfold D rotationCost
    constructor <;> linarith only [spin,err,f]
  have toss : ‖(∑ s ∈ I, G.chartError θ s v) - ∑ s, G.chartError θ s v‖ ≤
      12*A*T^3*D := by
    rw [← sum_add_sum_compl I (fun s => G.chartError θ s v),← sub_sub,sub_self,zero_sub,norm_neg]
    refine (norm_sum_le ..).trans ((sum_le_sum fun s _ => G.error_short hl hi θ s v).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have cost := miss.trans (mul_le_mul_of_nonneg_left dd (by positivity))
    exact (mul_le_mul cost (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 3))
      (by positivity) (by positivity)).trans_eq (by ring)
  have axes : ‖(∑ s, G.chartError θ s v) - (l*radialTotal G.fans θ) • pt v‖ ≤
      3120*T^3*D := by
    rw [← G.transported_total hl bal v]
    refine (G.offset_axes hl hi buf ok pin θ v).trans ?_
    have bill : 12*b.fixed + 8*h*(2*G.totalTwist θ+24*b.depth p l y) ≤ 780*T*D := by
      have step := mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 8))
        fees.1 (by positivity) (by positivity)
      change 8*h*_ ≤ _ at step
      linarith only [step,f,dd,le_mul_of_one_le_left d0 ht]
    refine (mul_le_mul hv bill (by positivity) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 2 ≤ 3)) d0]
  have area : ‖(l*radialTotal G.fans θ) • pt v - areaSlope b p y l a.analytic • pt v‖ ≤
      24*T^3*D := by
    have bound := (G.net_area hl hq buf ok card fixed θ).trans fees.2
    have len := reach v (hex v) le_rfl
    rw [finish] at len
    rw [← sub_smul,areaSlope,show l*radialTotal G.fans θ -
      3*l*(covered p l a.analytic (b.placed p y) b.K - b.free) =
      l*(radialTotal G.fans θ - 3*(covered p l a.analytic (b.placed p y) b.K - b.free)) by ring,
      norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hl]
    refine (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hi).trans bound)
      (len.trans hv) (norm_nonneg _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (show T ≤ T^3 by
      simpa only [pow_one] using pow_le_pow_right₀ ht (by decide : 1 ≤ 3)) d0]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (le_trans
    (add_le_add toss ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add axes area))) ?_)
  change _ ≤ (5000+12*A)*T^3*D
  linarith only [show 0 ≤ T^3*D by positivity]

end Orient.Vib.Pinned.Net
