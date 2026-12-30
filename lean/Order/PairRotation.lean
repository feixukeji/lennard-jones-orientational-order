import Order.SpinPieces
import Order.PairSpinMoment
import Order.PairSpinTest

noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

set_option maxHeartbeats 1300000 in
theorem pair_rotation (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ K > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {C t : ℝ} {M : ℕ} (G : Net b p y l a.analytic), l ≤ 1 → l ≤ p.L → p.L = M*l →
      Buffered a p b y l → (b.placed p y).card = b.fixed+b.free →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (V : Finset Lattice), 0 ∉ V →
      let μ := probability (P.energy t)
      Integrable (G.pairRotation θ V) μ ∧
        |∫ z, G.pairRotation θ V z ∂μ| ≤ K*(G.rotationCost θ + b.depth p l y) := by
  obtain ⟨A,hA,moment⟩ := pair_spin_moment w hc
  obtain ⟨B,hB,test⟩ := pair_spin_test w hc
  obtain ⟨D,hD,third⟩ := Mod.lattice_third
  let L := max A B
  let H := 1024*20000+rotationOverhead c
  have lp : 0 < L := hA.trans_le (le_max_left _ _)
  have oh := rotationOverhead_pos hc
  have hp : 0 < H := by unfold H; positivity
  refine ⟨D*(L*H),by positivity,?_⟩
  filter_upwards [moment,test,domains w,analytic_range w,tight_range w,chart_buffer w]
    with a pointEst testEst dom small tc buf
  intro l mem b p y C t M G hi low period ok card fixed pin F n m I bound hC P ht θ V nz μ
  have mar := dom.margin l mem
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  let X := G.rotationCost θ + b.depth p l y
  have rot := G.rotationCost_nn θ
  have dep : 0 ≤ b.depth p l y := by unfold Record.depth; positivity
  have xn : 0 ≤ X := add_nonneg rot dep
  let S (v : Lattice) (z : InputVec b) := ∑ s ∈ G.deepSet v, G.pairScore θ s v z z
  have each (v : Lattice) (hv : v ∈ V) :
      Integrable (S v) μ ∧ |∫ z, S v z ∂μ| ≤ (‖pt v‖^3)⁻¹*(L*H*X) := by
    have ne := ne_of_mem_of_not_mem hv nz
    let T := ‖pt v‖
    let J := G.deepSet v
    let r := L/T^6
    let Y (s : G.Sites) := G.patchBill θ s (hex v)
    let U (s : G.Sites) := G.pairScore θ s v
    have one : 1 ≤ T := Mod.tri_le ne 1
    have tp := zero_lt_one.trans_le one
    have rp : 0 < r := div_pos lp (pow_pos tp _)
    have yn (s) : 0 ≤ Y s := G.patchBill_nn ..
    have deep (s) (hs : s ∈ J) : G.pairDeep s v := (mem_filter.mp hs).2
    have point (s) (hs : s ∈ J) : Integrable (fun z => U s z z) μ ∧
        |∫ z, U s z z ∂μ| ≤ r*(Y s+(T^2)⁻¹) := by
      obtain ⟨int,pay⟩ := pointEst l mem G low ok card fixed pin bound hC P ht θ s ne (deep s hs)
      have le : A/T^6 ≤ r := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      exact ⟨int,pay.trans (mul_le_mul_of_nonneg_right le (add_nonneg (yn s) (by positivity)))⟩
    have layer : |∑ s ∈ J, ∫ z, U s z z ∂μ| ≤
        r*(1024*(∑ s ∈ J, Y s)+rotationOverhead c*b.depth p l y) := by
      refine G.rotation_layer hl low period small.1 tc buf ok card pin fixed bound hc hC P ht
        one rp J (G.deep_active hl fixed card ne) Y yn U ?_ point ?_
      · intro s _ z u eq
        have reach : (hex v:ℝ) ≤ 4*T := by
          unfold T
          linarith only [route_length v,norm_nonneg (pt v)]
        have same : G.tiltMap θ s v u = G.tiltMap θ s v z := by
          rw [G.tiltMap_apply,G.tiltMap_apply]
          exact G.shift_agrees θ s v u z (eq v reach)
        simp only [U,pairScore,ContinuousLinearMap.comp_apply,same]
      intro W _ ρ hρ high u hu
      obtain ⟨sq,pay⟩ := testEst l mem bound hC P ht θ ne W ρ hρ high u hu
      have le : B/T^6 ≤ r := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
      exact ⟨sq,pay.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) le 2) (sum_nonneg fun s _ => yn s)) (sq_nonneg _))⟩
    have size : (∑ s ∈ J, Y s) ≤ 20000*T^3 * G.rotationCost θ :=
      G.pair_patch_sum hl hi small.1 tc fixed pin θ ne J deep
    have total : 1024*(∑ s ∈ J, Y s)+rotationOverhead c*b.depth p l y ≤ T^3*(H*X) := by
      have left := size.trans (mul_le_mul_of_nonneg_left
        (show G.rotationCost θ ≤ X from le_add_of_nonneg_right dep) (by positivity))
      have right : b.depth p l y ≤ T^3*X := (show b.depth p l y ≤ X from
        le_add_of_nonneg_left rot).trans (le_mul_of_one_le_left xn (one_le_pow₀ one))
      exact (add_le_add (mul_le_mul_of_nonneg_left left (by norm_num : (0:ℝ) ≤ 1024))
        (mul_le_mul_of_nonneg_left right oh.le)).trans_eq (by unfold H; ring)
    refine ⟨integrable_finsetSum J (fun s hs => (point s hs).1),?_⟩
    change |∫ z, ∑ s ∈ J, U s z z ∂μ| ≤ (T^3)⁻¹*(L*H*X)
    rw [integral_finsetSum J (fun s hs => (point s hs).1)]
    refine layer.trans ((mul_le_mul_of_nonneg_left total rp.le).trans_eq ?_)
    unfold r
    field_simp
  refine ⟨integrable_finsetSum V (fun v hv => (each v hv).1),?_⟩
  change |∫ z, ∑ v ∈ V, S v z ∂μ| ≤ D*(L*H)*X
  rw [integral_finsetSum V (fun v hv => (each v hv).1)]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun v hv => (each v hv).2).trans ?_)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (third V nz) (by positivity : 0 ≤ L*H*X)).trans_eq
    (mul_assoc D (L*H) X).symm

end Orient.Vib.Pinned.Net
