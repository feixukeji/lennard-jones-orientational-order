import Order.WallScore

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {G : Net b p y l q}
    {F : b.Space → ℝ} {a : Params} {n m : ℕ} {I : Finset (TestIndex b m)}

lemma score_smooth (G : Net b p y l q) (a : Params) (n : ℕ) (I : Finset (TestIndex b m))
    (D : TestIndex b m → Vec 4) : ContDiff ℝ 1 (G.wallScore a n I D) := by
  have sm := (Mod.penalty_smooth (E := Vec 4) (Radial.join_mem n)).fderiv_right
    (m := 1) (by norm_num)
  unfold wallScore
  exact ContDiff.sum fun i _ =>
    (sm.comp (G.operator a i).contDiff).clm_apply (contDiff_const (c := D i))

lemma score_derivative (G : Net b p y l q) (a : Params) (n : ℕ) (I : Finset (TestIndex b m))
    (D : TestIndex b m → Vec 4) (x v : InputVec b) :
    fderiv ℝ (G.wallScore a n I D) x v =
      ∑ i ∈ I, Mod.D₂ (Mod.penalty (Radial.join n)) (G.operator a i x)
        (G.operator a i v) (D i) := by
  have sm := (Mod.penalty_smooth (E := Vec 4) (Radial.join_mem n)).fderiv_right
    (m := 1) (by norm_num)
  have term (i : TestIndex b m) :=
    ((sm.differentiable_one (G.operator a i x)).hasFDerivAt.comp x
      (G.operator a i).hasFDerivAt).clm_apply (hasFDerivAt_const (D i) x)
  have df := (HasFDerivAt.fun_sum (u := I) (fun i _ => term i)).fderiv
  simp only [Function.comp_def] at df
  unfold wallScore
  rw [df, _root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp [Mod.D₂]

lemma score_gradient (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (D : TestIndex b m → Vec 4)
    (x v : InputVec b) :
    (fderiv ℝ (G.wallScore a n I D) x v)^2 ≤
      G.scoreCost a n I D x * Mod.D₂ (P.energy t) x v v := by
  have hj := Radial.join_mem n
  obtain ⟨_,curv⟩ := Radial.curvature hj.2
  have hess (i : TestIndex b m) (w : Vec 4) :=
    Mod.penalty_hessian hj curv (G.operator a i x) w
  rw [G.score_derivative, mul_comm (G.scoreCost a n I D x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (wall_curvature bound hc hC P ht x v)
    (G.scoreCost_nn a n I D x))
  unfold scoreCost
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (fun i _ => (hess i (G.operator a i v)).1.1)
    (fun i _ => mul_nonneg (mul_nonneg (by norm_num) (G.strength_nn a n i x)) (sq_nonneg _)) ?_
  intro i _
  exact (wall_mixed n (G.operator a i x) (G.operator a i v) (D i)).trans
    (mul_le_mul_of_nonneg_left (hess i (D i)).2 (hess i (G.operator a i v)).1.1)

end Orient.Vib.Pinned.Net
