import Order.GraphPixels
import Order.PixelField
import Order.PixelCount
import Order.SignedCovariance

/-! Rotation work on a square. The variance bound is used only on
deterministic inputs of pointwise norm at most two. Random signs let
us sum those variances over the two component axes of all cells. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block FinVol Cpl

lemma pixel_trace {d M : ℕ} {B H : ℝ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
    (hb : 0 ≤ B) (hh : 0 ≤ H) (F : Vec d → Patch →ₗ[ℝ] ℝ) (P : Vec d → Patch)
    (support : ∀ z X Y, (∀ v ∈ Block.square (patchSize M), X v = Y v) → F z X = F z Y)
    (force : ∀ X : Patch, (∀ v ∈ Block.square (patchSize M), ‖X v‖ ≤ 2) →
      MemLp (fun z => F z X) 2 μ ∧ varianceCost μ (fun z => F z X) ≤ B)
    (field : ∀ j ≤ rootLevel M, ∀ i ∈ pixels M j,
      let g := fun z => pixelValue M j (P z) i
      MemLp g 2 μ ∧ (∫ z, g z ∂μ) = 0 ∧ (∫ z, g z^2 ∂μ) ≤ H*pixelRate M j) :
    Integrable (fun z => F z (P z)) μ ∧
      |∫ z, F z (P z) ∂μ| ≤ 4*(patchSize M:ℝ)^2*B+8*H := by
  let Y (j : ℕ) (z : Vec d) := F z (pixelField M j (P z))
  have step (j : ℕ) (hj : j ∈ range (rootLevel M+1)) :
      Integrable (Y j) μ ∧ |∫ z, Y j z ∂μ| ≤ pixelWeight M j*B +
        (pixels M j).card*(H*pixelRate M j)/pixelWeight M j := by
    let S := pixels M j
    let f (i : Fin S.card) (z : Vec d) := F z (pixelAxis (Block.point S i))
    let g (i : Fin S.card) (z : Vec d) := pixelValue M j (P z) (Block.point S i)
    have test (σ : Signs S.card) : (fun z => signDot σ (fun i => f i z)) =
        fun z => F z (signedPixel M j σ) := by
      funext z
      simp only [signedPixel,map_sum,map_smul,smul_eq_mul,signDot,f,S]
    have eq : Y j = fun z => ∑ i, f i z*g i z := by
      funext z
      unfold Y pixelField
      rw [map_sum,← Block.sum_point]
      exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
    rw [eq]
    refine signed_covariance f g (pixelWeight_pos M j) ?_
      (fun i => field j (Nat.le_of_lt_succ (mem_range.mp hj)) _ (point_mem S i))
    intro σ
    dsimp only
    rw [test]
    exact force _ (signed_pixel_bound M j σ)
  have eq : (fun z => F z (P z)) = fun z => ∑ j ∈ range (rootLevel M+1), Y j z := by
    funext z
    unfold Y
    rw [← map_sum]
    exact support z _ _ fun v hv => (pixel_sum _ _ _ hv).symm
  rw [eq]
  have int := fun j hj => (step j hj).1
  refine ⟨integrable_finsetSum _ int,?_⟩
  rw [integral_finsetSum _ int]
  exact (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum fun j hj => (step j hj).2).trans (pixel_prices hb hh))

variable {b : Record} {p : Period} {y : b.Space} {l c C t A B : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {s : G.Sites} {M : ℕ}
    {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}

def onSquare {q : ℝ} (G : Net b p y l q) (s : G.Sites) (r : ℕ)
    (L : InputVec b → InputVec b →L[ℝ] ℝ) :=
  ∀ z u, (∀ v ∈ Block.square r,
    G.lift ((flatten b).symm u) (move G.frame v s).1 =
      G.lift ((flatten b).symm z) (move G.frame v s).1) → L z u = L z z

theorem graph_covariance (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t)
    (ha : 1 ≤ A) (hm : 16 ≤ M) (upper : G.distance s ≤ A*M) (op : G.openAt s M)
    (L : InputVec b → InputVec b →L[ℝ] ℝ) (loc : G.onSquare s (patchSize M) L) (hb : 0 ≤ B)
    (force : ∀ u : InputVec b, (∀ i, ‖(flatten b).symm u i‖ ≤ 2) →
      MemLp (fun z => L z u) 2 (probability (P.energy t)) ∧
      varianceCost (probability (P.energy t)) (fun z => L z u) ≤ B) :
    Integrable (fun z => L z z) (probability (P.energy t)) ∧
      |∫ z, L z z ∂probability (P.energy t)| ≤ 4*(patchSize M:ℝ)^2*B + 8*pixelCost c A := by
  let S := Block.square (patchSize M)
  let f := Block.number S (patch_nonempty M)
  have fit : 2*patchSize M ≤ M := by have := (scale_bounds hm).1; omega
  obtain ⟨E,read⟩ := G.read_embedding op (square_in_ball fit) (patch_nonempty M)
  let X := fun z => Block.field f (evaluate E z)
  let W (z) := (L z).toLinearMap.comp (G.fill s S)
  have eq : (fun z => L z z) = fun z => W z (X z) := by
    funext z
    exact (loc z _ (G.fill_lift s S z (read z))).symm
  rw [eq]
  have := (probability_gibbs (P.regular ht)).1
  refine pixel_trace hb (pixelCost_pos hc ha).le W X ?_ ?_
    (G.graph_pixels hl low hq tc buf ok card pin fixed bound hc hC P ht ha hm upper op read)
  · exact fun z X Y e => congrArg (L z) (G.fill_eq s S e)
  exact fun X h => force _ (G.fill_bound s S X h)

end Orient.Vib.Pinned.Net
