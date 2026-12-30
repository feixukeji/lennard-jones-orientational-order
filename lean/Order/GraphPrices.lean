import Order.GraphTail
import Order.LocalWallMoment

noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl Block

variable {b : Record} {c A P : ℝ}

def localBill {D : Finset Lattice} {L : ℕ} (p₀ : Frame D L) (a : Params)
    (A P : ℝ) (top k : ℕ) (r : ℝ) (X : Field L) :=
  chargeScale A (16*P) (listFactor (listRadius a)) *
    ((1+listBill (listRadius a))*(D.card*2:ℕ) +
      ∑ i, (p₀.wallRows a k top (4*listRadius a*r) r X i)^26)

theorem graph_prices (w : Window) (hc : 0 < c) (ha : 0 < A) (hp : 0 < P) :
    ∃ B₀ : ℝ → ℝ, (∀ d ≥ 1, 0 < B₀ d) ∧ ∀ᶠ a in table w, ∀ d ≥ 1, ∀ B ≥ B₀ d,
      ∀ U H, Regular a.η H U → PlaneNorm a.η U a.normBudget → 0 ≤ a.normBudget →
      ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space} {C t : ℝ}
      {G : Net b p y l a.analytic} {m k : ℕ} {I : Finset (TestIndex b m)} {F : b.Space → ℝ},
      G.bounds false c C F → 0 < C → ∀ path : MassPath (G.lattice F a k I), 0 < t →
      (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
      b.K = univ.image (fun j => p.wrap (b.pin j)) →
      0 < a.b → 0 < a.β → 1 ≤ c*a.b^2/18432*a.β → 768 ≤ a.b^2*a.β →
      (∀ i ∈ I, G.chartAt (G.root i.1) (8*2^i.2.1.val)) →
      ∀ {M N L : ℕ} {D : Finset Lattice} {s : G.Sites} {f : Lattice → Fin N}
      {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b}, 0 < M → G.distance s ≤ d*M →
      G.openAt s M → narrow D M → D.card ≤ M^2 → G.Reads D s f E →
      ∀ (p₀ : Frame D L) (j : ℕ) (r : ℝ), 1 ≤ listRadius a → 1 ≤ r → 8*listRadius a*r ≤ M →
      (M:ℝ) ≤ (16384*listRadius a)*2^j*r → G.allTests s D (4*listRadius a*r) r I →
      ∀ R n, let μ := probability (path.energy t)
      let mass := √(2*t)
      Budget μ (fun z => localBill p₀ a A P m k r (placed p₀ f E z)) (B*M^2) ∧
        ∃ g, Budget μ g (B*64^j*decay M (Cpl.factor M mass)) ∧ ∀ z,
          2*A^2*normSq (G.outerValues a U R r n k I D f E z) / Cpl.weight M mass ≤ g z := by
  obtain ⟨K,hK,localWall⟩ := local_wall_moment
  obtain ⟨F,hF,far⟩ := graph_force_sum w hc
  let W := chargeScale A (16*P) (listFactor (Mod.radius w))
  let Q := listBill (Mod.radius w)
  let R := 16384*Mod.radius w
  have hw : 0 < W := by unfold W chargeScale listFactor; positivity
  have hq : 0 ≤ Q := by unfold Q listBill; positivity
  refine ⟨fun d => max (2*W*(1+Q+K)) (2*A^2*F d*R^6),
    fun _ _ => lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [far,Block.trace_table w 0 0] with a force par
  intro d hd B hB U H reg norm hn l mem b p y C t G m k I base bound hC path ht card pin fixed
    hb hβ rate big chart M N L D s f E hm upper openP narrowD size read p₀ j r rad hr fit gap
    tests T n μ mass
  obtain ⟨wall,tail⟩ := max_le_iff.mp hB
  have eq := par.2.2.1
  constructor
  · have : IsProbabilityMeasure μ := (probability_gibbs (path.regular ht)).1
    have room : 2*(4*listRadius a*r) ≤ M := by linarith only [fit]
    have scale : 4*r ≤ 4*listRadius a*r :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) rad) (zero_le_one.trans hr)
    have each := localWall bound hc hC hb hβ rate chart path ht openP narrowD room scale tests
      p₀ (placed p₀ f E) (placed_continuous p₀ f E).measurable (placed_read read p₀)
    have total := Budget.sum (s := univ) fun i _ => each i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    unfold localBill
    rw [eq] at total ⊢
    exact (Block.charge_budget (μ := μ) hK hw hq size total).mono
      (mul_le_mul_of_nonneg_right wall (sq_nonneg _))
  obtain ⟨g,pay,cost⟩ := force d hd U H reg norm hn l mem bound hC path ht card pin fixed
    hb hβ rate big chart hm upper openP narrowD.sub size read r hr (outerLists r n)
    (fun _ hi => (mem_filter.mp hi).2) (outerPairs l r n) (outer_large l r n) T
    (I \ nearTests I r) sdiff_subset (outer_wall I r)
  rw [eq] at gap rad
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by norm_num) rad
  have mp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have dp := decay_pos mp (zero_lt_one.trans_le (factor_ge M mass))
  have wp := weight_pos mp mass
  have scaled := pay.mul (by positivity : 0 ≤ 2*A^2/Cpl.weight M mass)
  refine ⟨_,scaled.mono ?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right tail (by positivity : 0 ≤ (64:ℝ)^j)) dp.le)
    have pos := hF d hd
    have lim := mul_le_mul_of_nonneg_left (Block.long_scale (m := mass) hm hr hR gap)
      (by positivity : 0 ≤ 2*A^2*F d)
    convert lim using 1 <;> ring
  intro z
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (cost z) (by positivity)

end Orient.Vib.Pinned.Net
