import Order.WallSpinMoment
import Order.WallSpinTest
import Order.SpinIndex
import Order.SpinPrice

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

lemma spin_sum (m : ℕ) :
    (∑ d : TestType m, spinRate d.1.val * ((2:ℝ)^d.1.val)^3) ≤ 120 := by
  have half : (∑ k ∈ range (m+1), (1/2:ℝ)^k) ≤ 2 := by
    linarith only [geom_sum_mul_neg (1/2:ℝ) (m+1),pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (m+1)]
  rw [← Fin.sum_univ_eq_sum_range] at half
  rw [Fintype.sum_sigma]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left half (by norm_num : (0:ℝ) ≤ 60)).trans_eq
    (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,spinRate,pow_right_comm (2:ℝ),← mul_pow,
    show (1/16:ℝ)*2^3 = 1/2 by norm_num]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Mod.test_count k.val) (by positivity)

lemma tests_split {b : Record} {p : Period} {y : b.Space} {r : Run} {j : ℕ}
    (X : TestIndex b (r.a.topBit j) → ℝ) :
    (∑ i ∈ testsAt r j p b y, X i) =
      ∑ d : TestType (r.a.topBit j), ∑ i ∈ univ.filter (fun i => deep r j p b y i d.1.val),
        X (i,d) := by
  rw [testsAt,sum_filter,Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun d _ => by rw [sum_filter]

def wallRotation {b : Record} {p : Period} {y : b.Space} {l q : ℝ} {m : ℕ}
    (G : Net b p y l q) (a : Params) (θ : G.Angles) (n : ℕ)
    (I : Finset (TestIndex b m)) (z : InputVec b) := ∑ i ∈ I, G.wallSpin a θ n i z z

set_option maxHeartbeats 1400000 in
theorem wall_rotation (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ r : Run, r.a = a → ∀ j, 0 < a.b →
      let l := r.spacing j
      0 < l → l ≤ 1 → ∀ {b : Record} {p : Period} {y : b.Space} {C t : ℝ}
      {M : ℕ} (G : Net b p y l a.analytic), l ≤ p.L → p.L = M*l →
      Buffered a p b y l → (b.placed p y).card = b.fixed+b.free →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      let I := testsAt r j p b y
      ∀ {F : b.Space → ℝ} {n : ℕ}, G.bounds false c C F → 0 < C →
      ∀ P : MassPath (G.lattice F a n I), 0 < t → ∀ θ : G.Angles,
      let μ := probability (P.energy t)
      Integrable (G.wallRotation a θ n I) μ ∧
        |∫ z, G.wallRotation a θ n I z ∂μ| ≤ K*(G.rotationCost θ + b.depth p l y) := by
  obtain ⟨U,hu,moment⟩ := wall_spin_moment hc
  obtain ⟨V,hv,test⟩ := wall_spin_test
  let D := max U V
  let A := 1024*260000+rotationOverhead c
  have oh := rotationOverhead_pos hc
  have dp : 0 < D := hu.trans_le (le_max_left ..)
  have ap : 0 < A := by unfold A; positivity
  refine ⟨120*D*A,by positivity,?_⟩
  filter_upwards [spin_price w hc,analytic_range w,tight_range w,deep_range w,chart_buffer w]
    with a price small tc ge buf
  intro r eq j hb l hl hi b p y C t M G low hp ok card fixed pin I F n bound hC P ht θ μ
  subst a
  let m := r.a.topBit j
  let J (d : TestType m) := univ.filter fun i => deep r j p b y i d.1.val
  have chart (i) (h : i ∈ I) := G.wall_chart hl small.1 tc fixed pin ge h
  have each (i) (h : i ∈ I) := moment G hl low small.1 tc buf ok card pin fixed bound hC hb
    price.1 P ht θ i h (chart i h) (G.deep_distance hl pin ge (mem_filter.mp h).2)
    (price.2 _ ht.le _)
  let X (i : TestIndex b m) := ∫ z, G.wallSpin r.a θ n i z z ∂μ
  have int := fun i h => (each i h).1
  refine ⟨integrable_finsetSum _ int,?_⟩
  unfold wallRotation
  rw [integral_finsetSum _ int]
  have eq : (∑ i ∈ I, X i) = ∑ d : TestType m, ∑ i ∈ J d, X (i,d) :=
    tests_split (p := p) (y := y) (r := r) (j := j) X
  have member (d) (i) (h : i ∈ J d) : (i,d) ∈ I :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  let Y (k : ℕ) (i : Fin b.free) := G.patchBill θ (G.root i) (4*2^k)
  have yn (k i) : 0 ≤ Y k i := G.patchBill_nn ..
  have level (d : TestType m) : |∑ i ∈ J d, X (i,d)| ≤ D*spinRate d.1.val *
      (1024*(∑ i ∈ J d, Y d.1.val i) + rotationOverhead c*b.depth p l y) := by
    have sr := spinRate_pos d.1.val
    refine G.root_layer hl low hp small.1 tc buf ok card pin fixed bound hc hC P ht
      (mul_pos dp sr) (J d) θ d ?_ ?_
    · intro i h
      have e := each (i,d) (member d i h)
      exact ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) sr.le)
        (add_nonneg (yn _ _) (by positivity)))⟩
    intro S sub ρ hr away u small
    obtain ⟨sq,cost⟩ := test bound hc hC hb price.1 chart P ht θ d (price.2 _ ht.le _)
      S (fun i h => member d i (sub h)) ρ hr away u small
    exact ⟨sq,cost.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hv.le sr.le) (mul_le_mul_of_nonneg_right
        (le_max_right ..) sr.le) 2) (sum_nonneg (fun _ _ => yn _ _))) (sq_nonneg _))⟩
  let B := G.rotationCost θ + b.depth p l y
  have rn := G.rotationCost_nn θ
  have dn : 0 ≤ b.depth p l y := by unfold Record.depth; positivity
  have bn : 0 ≤ B := add_nonneg rn dn
  change |∑ i ∈ I, X i| ≤ 120*D*A*B
  rw [eq]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (spin_sum m)
    (by positivity : 0 ≤ D*A*B)).trans_eq (by ring))
  rw [sum_mul]
  refine sum_le_sum fun d _ => (level d).trans ?_
  let k := d.1.val
  have patch := G.wall_patch_sum hl hi small.1 tc fixed pin ge θ k
  have one : 1 ≤ ((2:ℝ)^k)^3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have cost : 1024*(∑ i ∈ J d, Y k i)+rotationOverhead c*b.depth p l y ≤
      ((2:ℝ)^k)^3*A*B := by
    unfold A B
    have total : (∑ i ∈ J d, Y k i) ≤ 260000*((2:ℝ)^k)^3*G.rotationCost θ := patch
    linarith only [total,le_mul_of_one_le_left (mul_nonneg oh.le dn) one,
      show 0 ≤ ((2:ℝ)^k)^3*b.depth p l y by positivity,
      show 0 ≤ ((2:ℝ)^k)^3*rotationOverhead c*G.rotationCost θ by positivity]
  exact (mul_le_mul_of_nonneg_left cost (mul_nonneg dp.le (spinRate_pos k).le)).trans_eq
    (by unfold k; ring)

end Orient.Vib.Pinned.Net
