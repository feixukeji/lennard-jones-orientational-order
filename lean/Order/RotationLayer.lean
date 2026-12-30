import Order.SquareForce
import Order.TileWindow
import Order.CostCover
import Order.SpinTest

/-! The rotation contribution of a fixed list type and scale.
The input need only be bounded on deterministic fields. For a tile
shorter than the list use the individual moment bounds instead. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

def rotationOverhead (c : ℝ) := (1+8*pixelCost c 50000)*fringeCost 50000*6

lemma rotationOverhead_pos {c : ℝ} (hc : 0 < c) : 0 < rotationOverhead c := by
  have := pixelCost_pos hc (by norm_num : (1:ℝ) ≤ 50000)
  have := fringeCost_pos (by norm_num : (1:ℝ) ≤ 50000)
  unfold rotationOverhead
  positivity

variable {b : Record} {p : Period} {y : b.Space} {l c C t T r : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {M : ℕ}
    {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}

set_option maxHeartbeats 1500000 in
theorem rotation_layer (hl : 0 < l) (low : l ≤ p.L) (hp : p.L = M*l)
    (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer)
    (ok : Buffered a p b y l) (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t)
    (hT : 1 ≤ T) (hr : 0 < r) (J : Finset G.Sites) (active : J ⊆ G.activeSpokes)
    (Y : G.Sites → ℝ) (yn : ∀ s, 0 ≤ Y s)
    (L : G.Sites → InputVec b → InputVec b →L[ℝ] ℝ)
    (loc : ∀ s ∈ J, ∀ z u, (∀ v : Lattice, (hex v:ℝ) ≤ 4*T →
        G.lift ((flatten b).symm u) (move G.frame v s).1 =
        G.lift ((flatten b).symm z) (move G.frame v s).1) → L s z u = L s z z)
    (point : ∀ s ∈ J, let μ := probability (P.energy t)
      Integrable (fun z => L s z z) μ ∧ |∫ z, L s z z ∂μ| ≤ r*(Y s+(T^2)⁻¹))
    (test : ∀ D ⊆ J, ∀ ρ : ℝ, 0 < ρ → (∀ s ∈ D, ρ ≤ G.distance s) →
      ∀ u : InputVec b, (∀ i, ‖(flatten b).symm u i‖ ≤ 2) →
      let f := fun z => ∑ s ∈ D, L s z u
      let μ := probability (P.energy t)
      MemLp f 2 μ ∧ varianceCost μ f ≤ r^2 * (∑ s ∈ D, Y s)/ρ^2) :
    |∑ s ∈ J, ∫ z, L s z z ∂probability (P.energy t)| ≤
      r*(1024*(∑ s ∈ J, Y s)+rotationOverhead c*b.depth p l y) := by
  let μ := probability (P.energy t)
  let X (s) := if s ∈ J then ∫ z, L s z z ∂μ else 0
  let W (s) := if s ∈ J then Y s else 0
  have wn (s) : 0 ≤ W s := by unfold W; split; exact yn _; exact le_rfl
  let H := pixelCost c 50000
  have hn : 0 < H := pixelCost_pos hc (by norm_num)
  have localEst (k) (s) (hs : s ∈ G.fringe 50000 k) :
      |∑ w ∈ Block.square (16^k), X (move G.frame w s)| ≤
        r*1024*(∑ w ∈ Block.square (16^k), W (move G.frame w s)) + r*(1+8*H) := by
    rcases le_or_gt ((16:ℝ)^k) T with short|large
    · have atSite (e) : |X e| ≤ r*1024*W e + r*(T^2)⁻¹ := by
        unfold X W
        split
        · rename_i he
          linarith only [(point e he).2,mul_nonneg hr.le (yn e)]
        rw [abs_zero,mul_zero,zero_add]
        positivity
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ _ => atSite _).trans ?_)
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Block.square_card,Nat.cast_pow,
        Nat.cast_pow,Nat.cast_ofNat]
      have tp := zero_lt_one.trans_le hT
      have size := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) short 2)
        (by positivity : 0 ≤ r*(T^2)⁻¹)
      rw [mul_left_comm (T^2),mul_inv_cancel₀ (by positivity : T^2 ≠ 0),mul_one] at size
      linarith only [size,mul_pos hr hn]
    have hk : k ≠ 0 := by rintro rfl; rw [pow_zero] at large; exact large.not_ge hT
    obtain ⟨op,up⟩ := G.wide_open hl hq tc fixed pin card (by norm_num) hs hk
    let D := G.tileSet k s ∩ J
    have sub : D ⊆ J := inter_subset_right
    let U (z) := ∑ e ∈ D, L e z
    have loc' : G.onSquare (G.originAt k s) (Block.patchSize (wideSide k)) U := by
      intro z u eq
      simp only [U,_root_.sum_apply]
      refine sum_congr rfl fun e he => loc e (sub he) z u fun v hv => ?_
      have reach : hex v ≤ 4*16^k := by
        exact_mod_cast (hv.trans (mul_le_mul_of_nonneg_left large.le (by norm_num)))
      obtain ⟨w,hw,same⟩ := G.tile_reaches op (mem_inter.mp he).1 reach
      rw [same]
      exact eq w hw
    have price := G.square_force hl low hq tc buf ok card pin fixed bound hc hC P ht
      (by norm_num : (1:ℝ) ≤ 50000) up op U loc' hr
      (sum_nonneg (s := D) fun e _ => yn e) (fun u hu => by
        simp only [U,_root_.sum_apply]
        exact test D sub _ (by positivity)
          (fun e he => G.tile_depth hl pin (by norm_num) hs hk (mem_inter.mp he).1) u hu)
    simp only [U,_root_.sum_apply] at price
    rw [integral_finsetSum _ fun e he => (point e (sub he)).1] at price
    rw [G.tile_sum_eq op,G.tile_sum_eq op]
    simp only [X,W,← sum_filter,filter_mem_eq_inter]
    change |∑ e ∈ D, ∫ z, L e z z ∂μ| ≤ r*1024*(∑ e ∈ D, Y e)+r*(1+8*H)
    linarith only [price,hr]
  have total := G.cost_cover hl hp hq tc fixed pin card (by norm_num : (150:ℝ) ≤ 50000)
    X W (by positivity) localEst
  simp only [X,W,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr active] at total
  exact total.trans_eq (by unfold H rotationOverhead; ring)

end Orient.Vib.Pinned.Net
