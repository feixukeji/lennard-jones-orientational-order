import Order.MotionTest

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {r : Run} {j : ℕ}
    {c B t : ℝ} (G : Net b p y (r.spacing j) r.a.analytic)

lemma wall_budget (hl : 0 < r.spacing j) (hi : r.spacing j ≤ 1)
    (hq : r.a.analytic ≤ 1/100) (tc : TightCoverage r.a.analytic)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (ge : 1024 ≤ r.a.deepFactor) (θ : G.Angles) (hB : 0 < B)
    (decay : ∀ k : ℕ, exp (-((c+t/6)*r.a.b^2/18432)*r.a.β*2^k) * (2:ℝ)^k /
      r.a.b^2 ≤ (1/16:ℝ)^k) :
    let A := G.toFrames θ
    (∑ i ∈ testsAt r j p b y, wallPrice r.a c t B i *
      (‖G.wallBase A r.a i‖^2 + G.driftCost θ i)) ≤
      B*(55296+55296*(8*pointConstant))*120*260000*G.rotationCost θ := by
  intro A
  let f (i : Fin b.free) (k : ℕ) := G.patchBill θ (G.root i) (4*2^k)
  have nn (i k) : 0 ≤ f i k := G.patchBill_nn ..
  have bound (k : ℕ) : (∑ i ∈ univ.filter (fun i => deep r j p b y i k), f i k) ≤
      (260000*G.rotationCost θ)*((2:ℝ)^k)^3 :=
    (G.wall_patch_sum hl hi hq tc fixed pin ge θ k).trans_eq (by ring)
  have total := test_weight_sum f (260000*G.rotationCost θ)
    (mul_nonneg (by norm_num) (G.rotationCost_nn θ)) nn bound
  have := pointConstant_pos
  have pos : 0 ≤ B*(55296+55296*(8*pointConstant)) := by positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left total pos).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have price : 0 ≤ wallPrice r.a c t B i := by unfold wallPrice; positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add (G.base_sq θ i) le_rfl) price).trans ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (decay i.2.1.val) (nn i.1 i.2.1.val)) pos)
  unfold wallPrice driftCost wallScale wallPatchCost f
  ring

end Orient.Vib.Pinned.Net
