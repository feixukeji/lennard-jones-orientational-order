import Order.PairTotal
import Order.PairScore

noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

theorem pair_variance (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ B > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {C t : ℝ} {G : Net b p y l a.analytic} {F : b.Space → ℝ} {n m : ℕ}
      {I : Finset (TestIndex b m)}, G.bounds false c C F → 0 < C →
      ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (R : ℝ) (V : Finset Lattice), 0 ∉ V → ∀ h : InputVec b,
      ∃ T : ForceTest (P.energy t) (probability (P.energy t))
        (fun z => -(G.routedScore θ R V z h)/12),
        T.expense ≤ B * fourthSum V * G.routedTilt θ R V h := by
  obtain ⟨K,hK,score⟩ := pair_score w
  refine ⟨4*K^2/c,by positivity,?_⟩
  filter_upwards [score] with a est
  intro l hl b p y C t G F n m I bound hC P ht θ R V nz h
  have hp := probability_gibbs (P.regular ht)
  have prob := hp.1
  have second := gibbs_second (P.regular ht) hp
  let f v s (x : InputVec b) := G.pairScore θ s v x h
  let g v s := ‖G.shiftRead θ s h v‖^2
  let S (x : InputVec b) := ∑ v ∈ V, ∑ s ∈ G.pairRoots R v, f v s x
  have each (v) (hv : v ∈ V) (s : G.Sites) :=
    est l hl G θ s (ne_of_mem_of_not_mem hv nz) h
  have sm : ContDiff ℝ 1 S :=
    ContDiff.sum fun v hv => ContDiff.sum fun s _ => (each v hv s).1
  have square : MemLp S 2 (probability (P.energy t)) := by
    unfold S
    refine memLp_finsetSum V fun v hv => memLp_finsetSum (G.pairRoots R v) fun s _ => ?_
    exact (each v hv s).2.1 _ second
  have total : (fun z => -(G.routedScore θ R V z h)/12) = fun z => -(12:ℝ)⁻¹*S z := by
    simp only [routedScore,_root_.sum_apply,S,f,div_eq_inv_mul,mul_neg,neg_mul]
  rw [total]
  let B := 4*K^2/c * fourthSum V * G.routedTilt θ R V h
  have gn (v s) : 0 ≤ g v s := sq_nonneg _
  have bn : 0 ≤ B := mul_nonneg (mul_nonneg (by positivity) (fourthSum_nn V))
    (G.weigh_nn R V gn)
  have fee : Budget (probability (P.energy t)) (fun _ => B) B :=
    ⟨integrable_const _,by rw [integral_const,probReal_univ,one_smul]⟩
  refine test_of_gradient (P.regular ht) (contDiff_const.mul sm) (square.const_mul _)
    (fun _ => bn) fee ?_
  intro x z
  let u := (flatten b).symm z
  have diff : (fderiv ℝ S x z)^2 ≤
      G.routedTilt θ R V h * (4*K^2*fourthSum V * G.gradient false u) := by
    unfold S
    rw [derivative_double V (G.pairRoots R) f x z
      (fun v hv s _ => (each v hv s).1.differentiable_one x)]
    refine G.weigh_dual nz R false u hK (fun v s => fderiv ℝ (f v s) x z) g gn ?_
    intro v hv s _
    rw [show √(g v s) = ‖G.shiftRead θ s h v‖ from Real.sqrt_sq (norm_nonneg _)]
    exact (each v hv s).2.2 x z
  have low : c*G.gradient false u ≤ Mod.D₂ (P.energy t) x z z :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*t*‖z‖^2)).trans
      (lattice_lower bound hc hC P ht x z)
  have upper : (fderiv ℝ S x z)^2 ≤ B * Mod.D₂ (P.energy t) x z z := by
    refine diff.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left low bn))
    unfold B
    field_simp
  rw [fderiv_const_mul (sm.differentiable_one x),smul_apply,smul_eq_mul,mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (by norm_num)).trans upper

end Orient.Vib.Pinned.Net
