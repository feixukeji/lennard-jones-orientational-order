import Order.WallProjection
import Order.WallProbe
import Order.WallWeights

/-! In the complete lattice every contrast kills the affine patch.
Apply the area comparison to each labelled test, then sum the
exponentially damped bounds, retaining the multiplicities. -/
noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

set_option maxHeartbeats 2600000 in
theorem wall_bulk (w : Window) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ B : ℝ → ℝ, ∀ᶠ a in table w, ∀ r : Run, r.a = a →
    ∀ j, r.Input j → a.Valid → let l := r.spacing j
    l ∈ interval a.w → l ≤ 1 →
    ∀ {b : Record} {p : Period} {y : b.Space} {C t R T : ℝ}
      {G : Net b p y l a.analytic} {k n : ℕ} {v : Copies b},
    G.bounds false c C (G.smoothEnergy false a (r.U j) R T v n) → 0 < C →
    ∀ P : MassPath (G.lattice (G.smoothEnergy false a (r.U j) R T v n) a k
      (testsAt r j p b y)), 0 < t → (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
    b.K = univ.image (fun i => p.wrap (b.pin i)) → Buffered a p b y l → r.reference j p →
    p.L ≤ 16*2^n → R ≤ 2^n/(2*l) → ∀ {L : ℕ} {C' : ℝ},
    Mod.Valid a (r.U j) l e C' L → a.M j ≤ L → 8*2^(r.a.topBit j) ≤ L →
    ∀ _i : Vib.Sites L, ∀ θ : G.Angles, G.balanced θ →
    let μ := probability (P.energy t)
    |∫ z, G.offsetWalls a θ k (testsAt r j p b y) z ∂μ| ≤
      B a.deepFactor*(G.rotationCost θ + b.depth p l y) := by
  obtain ⟨K,hK,transfer⟩ := bulk_transfer w hc he
  obtain ⟨A,hA,left⟩ := wall_strength (by decide : 2 ≠ 0)
  obtain ⟨B,hB,right⟩ := Mod.wall_strength midpointTransport brascampLieb (by decide : 2 ≠ 0)
  let M := 1+(A+B)
  let price (u : ℝ) := 2*40000000*M*(260000+(K u+chartCharge u))
  refine ⟨fun u => 20*price u,?_⟩
  filter_upwards [transfer,weight_price w hc,weight_price w (by positivity : 0 < 2*e),
    analytic_range w,tight_range w,deep_range w] with a est graphPay torusPay small tc ge
  intro r eq j inp val l mem hi b p y C t R T G k n v bound hC P ht card pin fixed ok ref
    width big L C' valid le top i θ bal μ
  subst a
  let m := r.a.topBit j
  let u := r.a.deepFactor
  let X := G.rotationCost θ + b.depth p l y
  let ν := Mod.measure (regularBase r.a (r.U j) m l k (M := L)) t
  let Y (d : TestType m) (z) := ∑ s ∈ G.wallRoots d.1.val,
    wallShift r.a k d.2 (G.chartError θ s) (G.naturalRead s z)
  have up : 0 ≤ u := by unfold u; linarith only [ge]
  have hl : 0 < l := by linarith only [valid.margin.gap,valid.margin.eta]
  have hm : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have mp := zero_lt_one.trans_le hm
  have kp := hK u up
  have cp := chartCharge_pos u
  have pp : 0 < price u := by unfold price; positivity
  have dn : 0 ≤ b.depth p l y := by unfold Record.depth; positivity
  have xn : 0 ≤ X := add_nonneg (G.rotationCost_nn θ) dn
  obtain ⟨hb,hs,beta,gprice⟩ := graphPay
  have bp := zero_lt_one.trans_le beta
  have : IsProbabilityMeasure μ := (probability_gibbs (P.regular ht)).1
  have : IsProbabilityMeasure ν := (valid.gibbs m k ht 0).1
  have graph (d : TestType m) (s) (h : s ∈ G.wallRoots d.1.val) :
      Budget μ (fun z => wallWeight r.a k d.2 (G.naturalRead s z)) M := by
    obtain ⟨i',mem,idx,agree⟩ := G.argument_match hl small.1 tc fixed pin ge d s h
    have cost := left bound hc hC hb bp hl small.1 tc fixed pin ge P ht i' mem
    rw [idx] at cost
    exact (weight_law (μ := μ) (Q := G.naturalRead s) (n := k) (d := d.2)
      hA.le (gprice _) agree cost).mono (add_le_add le_rfl (le_add_of_nonneg_right hB.le))
  have torus (d : TestType m) (i' : Vib.Sites L) :
      Budget ν (fun z => wallWeight r.a k d.2 (torusPatch i' z)) M := by
    have cost := right valid top ht k (i',d)
    have decay := torusPay.2.2.2 d.1.val
    rw [show 2*e*r.a.b^2/18432 = e*r.a.b^2/9216 by ring] at decay
    exact (weight_law (μ := ν) (Q := torusPatch i') (n := k) (d := d.2)
      hB.le decay (argument_periodic hb i' d) cost).mono
        (add_le_add le_rfl (le_add_of_nonneg_left hA.le))
  have each (d : TestType m) : Integrable (Y d) μ ∧
      |∫ z, Y d z ∂μ| ≤ spinRate d.1.val*((2:ℝ)^d.1.val)^3 * (price u*X) := by
    let N : ℕ := 4*2^d.1.val
    let H := (2:ℝ)^d.1.val
    let W := 40000000*spinRate d.1.val
    have sr := spinRate_pos d.1.val
    have wp : 0 < W := by unfold W; positivity
    have len : (N:ℝ) ≤ 4*H := by unfold N H; push_cast; exact le_rfl
    obtain ⟨ig,_,cost⟩ := est r rfl j inp val mem hi bound hC P ht card pin fixed ok ref
      width big valid le top i θ bal _ (G.wallRoots_sub d.1.val) N H u W M
      (one_le_pow₀ (by norm_num)) len up wp.le hm
      (G.wallRoots_all hl ge fixed card (Nat.le_of_lt_succ d.1.isLt))
      (wallShift r.a k d.2) (wallWeight r.a k d.2)
      (fun q _ => wall_linear r.a k d.2 q)
      (fun {_} Q _ sm h _ => wall_continuous r.a k d.2 Q sm h)
      (by
        intro h _ D hd size q _
        have work := wall_factors hb hs beta k d.2 h hd size q
        exact ⟨work.1,fun q' _ => work.2 q'⟩)
      (graph d) (torus d)
    have zero (z) : wallShift r.a k d.2 pt (torusPatch i z) = 0 := by
      rw [wallShift,test_ideal d.2 1,smul_zero,map_zero]
    simp only [zero,integral_zero,mul_zero,sub_zero] at cost
    have agg := G.wallRoots_bill hl hi small.1 tc fixed pin ge θ d.1.val
    have patch := agg.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dn)
      (by positivity : 0 ≤ 260000*H^3))
    refine ⟨ig,cost.trans ((mul_le_mul_of_nonneg_left (add_le_add patch le_rfl)
      (by positivity : 0 ≤ 2*W*M)).trans_eq ?_)⟩
    unfold price X H W u
    ring
  have eq := G.wall_projection hl small.1 tc fixed pin ge hb bp θ k
  have mass : 6*(∫ z, G.offsetWalls r.a θ k (testsAt r j p b y) z ∂μ) =
      ∑ d : TestType m, ∫ z, Y d z ∂μ := by
    rw [← integral_const_mul,← integral_finsetSum univ (fun d _ => (each d).1)]
    exact integral_congr_ae (.of_forall eq)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 6)
  conv_lhs => rw [← abs_of_pos (by norm_num : (0:ℝ) < 6),← abs_mul,mass]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun d _ => (each d).2).trans ?_)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (spin_sum m) (mul_nonneg pp.le xn)).trans_eq
    (by unfold u X; ring)

end Orient.Vib.Pinned.Net
