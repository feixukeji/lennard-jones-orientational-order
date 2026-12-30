import Order.PixelEstimate
import Order.ReadFill

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block FinVol Cpl

def pixelCost (c A : ℝ) := (12288 + pointConstant*(1+256*(A+1)))/c

lemma pixelCost_pos {c A : ℝ} (hc : 0 < c) (ha : 1 ≤ A) : 0 < pixelCost c A := by
  have := pointConstant_pos
  have := zero_lt_one.trans_le ha
  unfold pixelCost
  positivity

variable {b : Record} {p : Period} {y : b.Space} {l c C t A : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {s : G.Sites} {M N : ℕ}
    {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}

lemma pixel_point (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (ha : 1 ≤ A) (hm : 16 ≤ M) (upper : G.distance s ≤ A*M)
    (z : InputVec b) {v : Lattice} (hv : v ∈ Block.square (patchSize M)) :
    ‖G.readPatch s ((flatten b).symm z) v‖^2 ≤ pointConstant*(1+256*(A+1))*(patchSize M:ℝ)^2 *
      G.gradient false ((flatten b).symm z) := by
  let e := move G.frame v s
  have fit : 2*patchSize M ≤ M := by have := (scale_bounds hm).1; omega
  have r : 1 ≤ (patchSize M:ℝ) := by exact_mod_cast size_pos M
  have wide : (M:ℝ) ≤ 256*patchSize M := by exact_mod_cast (scale_bounds hm).2.1
  have gap : G.distance e - G.distance s ≤ 2*(hex v:ℝ) := (abs_le.mp (G.distance_gap hl pin s v)).2
  have len : 2*(hex v:ℝ) ≤ M := by
    exact_mod_cast (show 2*hex v ≤ M by
      have h := Rec.Fibre.in_ball.mp (square_in_ball (le_refl (2*patchSize M)) hv)
      have := (scale_bounds hm).1
      omega)
  have up : 1+log (1+G.distance e) ≤ (1+256*(A+1))*(patchSize M:ℝ)^2 := by
    have nn : 0 < 1+G.distance e := add_pos_of_pos_of_nonneg one_pos (G.depth_range hl pin e).1
    have ap := zero_le_one.trans ha
    have sq := le_self_pow₀ r (by decide : (2:ℕ) ≠ 0)
    linarith only [log_le_sub_one_of_pos nn,r,gap,len,upper,wide,
      mul_le_mul_of_nonneg_left wide ap,sq,mul_le_mul_of_nonneg_left sq ap]
  have point := G.moving_point hl low hq tc buf ok card pin fixed
    (fun _ => LinearIsometryEquiv.refl ℝ Plane) false z e
  rw [readPatch,components,LinearIsometryEquiv.norm_map]
  refine point.trans (mul_le_mul_of_nonneg_right ?_ (G.gradient_nn ..))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left up pointConstant_pos.le

lemma graph_pixels (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t)
    (ha : 1 ≤ A) (hm : 16 ≤ M) (upper : G.distance s ≤ A*M) (op : G.openAt s M)
    {f : Lattice → Fin N} {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b}
    (read : G.Reads (Block.square (patchSize M)) s f E)
    (j : ℕ) (hj : j ≤ rootLevel M) (i : Pixel) (hi : i ∈ pixels M j) :
    let g := fun z => pixelValue M j (Block.field f (evaluate E z)) i
    let μ := probability (P.energy t)
    MemLp g 2 μ ∧ (∫ z, g z ∂μ) = 0 ∧ (∫ z, g z^2 ∂μ) ≤ pixelCost c A * pixelRate M j := by
  have pos := pixelCost_pos hc ha
  have ap := zero_lt_one.trans_le ha
  have pc := pointConstant_pos
  have base (x v : InputVec b) :
      (12288+pointConstant*(1+256*(A+1)))*G.gradient false ((flatten b).symm v) ≤
        pixelCost c A * Mod.D₂ (P.energy t) x v v := by
    have lo : c*G.gradient false ((flatten b).symm v) ≤ Mod.D₂ (P.energy t) x v v :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2*t*‖v‖^2)).trans
        (lattice_lower bound hc hC P ht x v)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lo pos.le)
    rw [← mul_assoc,pixelCost,div_mul_cancel₀ _ hc.ne']
  refine pixel_estimate hj (P.chart ht E) f pos.le ?_ ?_ i hi
  · intro x v
    have fit : 2*patchSize M ≤ M := by have := (scale_bounds hm).1; omega
    have grad := (read_forms hl (size_pos M) fit op read v).2
    apply le_trans _ (base x v)
    refine (mul_le_mul_of_nonneg_left grad (by positivity)).trans ?_
    linarith only [show 0 ≤ pointConstant*(1+256*(A+1))*G.gradient false ((flatten b).symm v)
      by have := G.gradient_nn false ((flatten b).symm v); positivity]
  intro x z v hv
  change ‖Block.field f (evaluate E z) v‖^2 ≤ _ * Mod.D₂ (P.energy t) x z z
  rw [read z v hv,mul_right_comm (pixelCost c A)]
  refine (G.pixel_point hl low hq tc buf ok card pin fixed ha hm upper z hv).trans ?_
  rw [mul_right_comm _ ((patchSize M:ℝ)^2)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 12288)) (G.gradient_nn ..)).trans (base x z))
    (sq_nonneg _)

end Orient.Vib.Pinned.Net
