import Order.WideTile

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block FinVol

lemma variance_mul {d : ℕ} (μ : Measure (Vec d)) (f : Vec d → ℝ) (c : ℝ) :
    varianceCost μ (fun z => c * f z) = c^2 * varianceCost μ f := by
  unfold varianceCost
  rw [integral_const_mul]
  simp_rw [← mul_sub,mul_pow,integral_const_mul]

variable {b : Record} {p : Period} {y : b.Space} {l c C t A B r : ℝ} {a : Params}
    (G : Net b p y l a.analytic) {s : G.Sites} {k : ℕ}
    {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)}

lemma square_force (hl : 0 < l) (low : l ≤ p.L) (hq : a.analytic ≤ 1/100)
    (tc : TightCoverage a.analytic) (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t)
    (ha : 1 ≤ A) (upper : G.distance s ≤ A*wideSide k) (op : G.openAt s (wideSide k))
    (L : InputVec b → InputVec b →L[ℝ] ℝ) (loc : G.onSquare s (patchSize (wideSide k)) L)
    (hr : 0 < r) (hb : 0 ≤ B)
    (force : ∀ u : InputVec b, (∀ i, ‖(flatten b).symm u i‖ ≤ 2) →
      MemLp (fun z => L z u) 2 (probability (P.energy t)) ∧
      varianceCost (probability (P.energy t)) (fun z => L z u) ≤ r^2 * B / ((16:ℝ)^k)^2) :
    |∫ z, L z z ∂probability (P.energy t)| ≤ r*(1024*B+8*pixelCost c A) := by
  let D := fun z => r⁻¹ • L z
  have supp : G.onSquare s (patchSize (wideSide k)) D := by
    intro z u h
    simp only [D,smul_apply,loc z u h]
  have cost := G.graph_covariance hl low hq tc buf ok card pin fixed bound hc hC P ht ha
    (wide_ge k) upper op D supp (by positivity : 0 ≤ B/((16:ℝ)^k)^2)
  have est : |∫ z, D z z ∂probability (P.energy t)| ≤
      4*(patchSize (wideSide k):ℝ)^2 * (B/((16:ℝ)^k)^2)+8*pixelCost c A := by
    refine (cost ?_).2
    intro u hu
    obtain ⟨lp,fee⟩ := force u hu
    simp only [D,smul_apply,smul_eq_mul]
    refine ⟨lp.const_mul _,?_⟩
    rw [variance_mul _ (fun z => L z u)]
    exact (mul_le_mul_of_nonneg_left fee (sq_nonneg r⁻¹)).trans_eq (by field_simp)
  simp only [D,smul_apply,smul_eq_mul,integral_const_mul,abs_mul,abs_inv,abs_of_pos hr] at est
  rw [wide_scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    show 4*(16*(16:ℝ)^k)^2*(B/((16:ℝ)^k)^2) = 1024*B by field_simp; ring] at est
  exact (inv_mul_le_iff₀ hr).mp est

end Orient.Vib.Pinned.Net
