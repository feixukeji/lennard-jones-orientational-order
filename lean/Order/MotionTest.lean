import Order.WallTrace
import Order.ChartPrices
import Order.AnglePoint
import Order.WallRoom
import Order.TestNorm
import Orient.Vib.Gra.Bulk

/-! Bounds on the two changes of the wall argument in Appendix C.
The operator estimate works in both graph metrics. -/
noncomputable section
open LJ LJ.Local Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {r : Run} {j m : ℕ} {l : ℝ} {a : Params}
    (G : Net b p y l a.analytic)

def wallScale (a : Params) (k : ℕ) := (2:ℝ)^k / a.b^2

def wallPatchCost (θ : G.Angles) (i : TestIndex b m) :=
  G.patchBill θ (G.root i.1) (4*2^i.2.1.val)

def driftCost (θ : G.Angles) (i : TestIndex b m) :=
  55296*(8*pointConstant)*wallScale a i.2.1.val*G.wallPatchCost θ i

lemma driftCost_nn (θ : G.Angles) (i : TestIndex b m) : 0 ≤ G.driftCost θ i := by
  have := pointConstant_pos
  unfold driftCost wallScale
  exact mul_nonneg (by positivity) (G.patchBill_nn ..)

lemma testCoords_ideal (d : TestIndex b m) (l : ℝ) : testCoords d (triPoint l) = 0 := by
  have affine : AffinePatch (triPoint l) := by
    intro i j
    rw [triPoint_add,triPoint_zero,sub_zero]
  change fourCoords ((tests _).get d.2.2 (triPoint l)) = _
  rw [affine.vanish (List.get_mem _ d.2.2),map_zero]

lemma base_sq (θ : G.Angles) (i : TestIndex b m) :
    ‖G.wallBase (G.toFrames θ) a i‖^2 ≤
      55296*wallScale a i.2.1.val*G.wallPatchCost θ i := by
  have h := testCoords_bound i (G.chartError θ (G.root i.1))
    (G.patchBill_nn θ (G.root i.1) (4*2^i.2.1.val)) fun v hv =>
      G.patch_offset θ _ (Rec.Fibre.in_ball.mp hv)
  rw [chartError,map_sub,testCoords_ideal,sub_zero,G.local_root] at h
  rw [wallBase,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
    (by unfold wallScale wallPatchCost; ring)

lemma motion_dual (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (ht : 1 ≤ a.β)
    (θ : G.Angles) (i : TestIndex b m)
    (deep : 12*((4*2^i.2.1.val:ℕ):ℝ) ≤ G.distance (G.root i.1)) (phys : Bool) (z : InputVec b) :
    ‖(G.physicalOp (G.toFrames θ) a i-G.operator a i) z‖^2 ≤
      G.driftCost θ i * G.metricGradient (G.toFrames θ) phys z := by
  let X : Patch := fun v => G.misalignment θ (G.root i.1) v z
  have eq : G.inFrame (G.toFrames θ) i.1 z -
      G.diff false ((flatten b).symm z) (G.root i.1) = X := by
    funext v
    unfold X misalignment
    rw [G.local_root]
    rfl
  have pn := G.patchBill_nn θ (G.root i.1) (4*2^i.2.1.val)
  have gn := G.metricGradient_nn (G.toFrames θ) phys z
  have pc := pointConstant_pos
  have test := testCoords_bound i X (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) pc.le) pn) gn) fun v hv =>
      G.angle_point hl low hq tc buf ok card pin fixed θ phys z deep (Rec.Fibre.in_ball.mp hv)
  have scale : (2:ℝ)^i.2.1.val/(a.b^2*a.β) ≤ wallScale a i.2.1.val := by
    rw [← div_div,wallScale]
    exact div_le_self (by positivity) ht
  rw [physical_error,eq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,
    sq_sqrt (by positivity),mul_pow,sq_sqrt (zero_le_one.trans ht)]
  exact (mul_le_mul scale test (sq_nonneg _) (by unfold wallScale; positivity)).trans_eq
    (by unfold driftCost wallPatchCost; ring)

end Orient.Vib.Pinned.Net
