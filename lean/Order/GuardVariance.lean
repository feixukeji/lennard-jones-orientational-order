import Order.GuardWork
import Order.MotionTotal
import Order.GuardAlgebra

/-! The force test for a correction list summed over all sites and
scales. The affine subtraction is constant in the sample and therefore
does not contribute to the variance. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

def seriesSum (B : ℝ) (m n : ℕ) := ∑ k ∈ range n, (4/63:ℝ)^k *
  (listLog (B*2^k))^m * (1+8*(B*2^k))^3

lemma seriesSum_nn {B : ℝ} (hb : 5 ≤ B) (m n : ℕ) : 0 ≤ seriesSum B m n := by
  have bp : 0 < B := by linarith only [hb]
  refine sum_nonneg fun k _ => ?_
  have := zero_le_one.trans (listLog_ge (by positivity : 0 ≤ B*2^k))
  positivity

set_option maxHeartbeats 1200000 in
theorem guard_variance (w : Window) :
    ∀ᶠ a in table w, ∀ {b : Record} {p : Period} {y : b.Space} {l L c C t : ℝ} {U : Correction}
      (G : Net b p y l a.analytic), Margin a (l/2) → Regular a.η L U →
      PlaneNorm a.η U a.normBudget → 5 ≤ listRadius a →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < c → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ (θ : G.Angles) (N : ℕ) (h : InputVec b) (r : ℝ),
      ∃ T : ForceTest (P.energy t) (probability (P.energy t))
          (fun x => r - G.totalScore a U θ N x h / 6),
        T.expense ≤ 384*seriesSum (listRadius a) 1 N/c * G.motionTotal θ (listRadius a) N h := by
  filter_upwards [score_table w,analytic_range w,tight_range w] with a score small tc
  intro b p y l L c C t U G mar reg norm hb fixed pin F n m I bound hc hC P ht θ N h r
  have hl : 0 < l := by linarith only [mar.eta,mar.gap]
  have htst := score G mar reg norm θ
  have prob := (probability_gibbs (P.regular ht)).1
  let B := listRadius a
  let M (k : ℕ) (s : G.Sites) := G.motionSize θ (B*2^k) s h
  let W (k : ℕ) := (4/63:ℝ)^k
  let f k s (x : InputVec b) := G.listScore a U θ k s x h
  let S (x : InputVec b) := ∑ k ∈ range N, ∑ s ∈ G.core B k, f k s x
  have sm (k s) : ContDiff ℝ 1 (f k s) := G.listScore_smooth mar reg θ k s h
  have regS : ContDiff ℝ 1 S := ContDiff.sum fun k _ => ContDiff.sum fun s _ => sm k s
  have total : (fun x => r-G.totalScore a U θ N x h / 6) =
      fun x => r-(6:ℝ)⁻¹*S x := by
    simp only [totalScore,_root_.sum_apply,S,f,B,div_eq_inv_mul]
  rw [total]
  have square : MemLp S 2 (probability (P.energy t)) := by
    refine MemLp.of_bound regS.continuous.aestronglyMeasurable
      (∑ k ∈ range N, ∑ s ∈ G.core B k, W k * √(M k s)) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ =>
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ => (htst k s x h 0).1))
  let K := 384*seriesSum B 1 N/c * G.motionTotal θ B N h
  have kn : 0 ≤ K := mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
    (seriesSum_nn hb 1 N)) hc.le) (G.motionTotal_nn ..)
  have fee : Budget (probability (P.energy t)) (fun _ => K) K :=
    ⟨integrable_const _,by rw [integral_const,probReal_univ,one_smul]⟩
  refine test_of_gradient (P.regular ht) (contDiff_const.sub (contDiff_const.mul regS))
    ((memLp_const _).sub (square.const_mul _)) (fun _ => kn) fee ?_
  intro x v
  let u := (flatten b).symm v
  have diff : (fderiv ℝ S x v)^2 ≤ G.motionTotal θ B N h * G.readTotal false B N u := by
    unfold S
    rw [derivative_double _ _ f _ _ (fun k _ s _ => (sm k s).differentiable_one _)]
    exact joint_sum_sq _ _ _ M (fun k s => patchMax (B*2^k) (G.naturalRead s v)) W
      (fun _ _ => by unfold W; positivity) (fun _ _ _ _ => G.motionSize_nn ..)
      (fun k _ s _ => (htst k s x h v).2)
  have read := G.read_total hl small.1 tc fixed pin hb N false u
  have low : c*G.gradient false u ≤ Mod.D₂ (P.energy t) x v v :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*t*‖v‖^2)).trans
      (lattice_lower bound hc hC P ht x v)
  have upper := (diff.trans (mul_le_mul_of_nonneg_left read (G.motionTotal_nn ..))).trans
    (le_trans (le_of_eq (show G.motionTotal θ B N h * (384*seriesSum B 1 N*G.gradient false u) =
      K*(c*G.gradient false u) by unfold K; field_simp)) (mul_le_mul_of_nonneg_left low kn))
  rw [fderiv_fun_sub (differentiableAt_const _) ((regS.differentiable_one x).const_mul _),
    fderiv_const_mul (regS.differentiable_one x),fderiv_const_apply]
  rw [zero_sub,neg_apply,smul_apply,smul_eq_mul]
  linarith only [upper,sq_nonneg (fderiv ℝ S x v)]

end Orient.Vib.Pinned.Net
