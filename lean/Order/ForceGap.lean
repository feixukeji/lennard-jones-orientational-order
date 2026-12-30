import Order.WallScore

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {G : Net b p y l q}
    {F H : b.Space → ℝ} {a : Params} {n m : ℕ} {I J : Finset (TestIndex b m)}

lemma response_force (bf : G.bounds false c C F) (bh : G.bounds true c C H)
    (hc : 0 < c) (hC : 0 < C) (A : Frames b) (sub : J ⊆ I)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (x z : InputVec b) :
    (G.physicalSystem H A a n (I \ J) t (P.tilt t)).diff (P.energy t) x z =
      fderiv ℝ (energyDelta A F H) x z +
        G.wallScore a n I (fun i => G.wallDelta A a J i z) x := by
  have tilt : fderiv ℝ (P.energy t) x =
      fderiv ℝ (massive (G.lattice F a n I) t) x - innerSL ℝ (P.tilt t) :=
    (((P.smooth t ht).1.differentiable (by norm_num) x).hasFDerivAt.sub
      (innerSL ℝ (P.tilt t)).hasFDerivAt).fderiv
  have df : DifferentiableAt ℝ (fun u => F ((flatten b).symm u)) x :=
    (bf.1.comp (flatten b).symm.contDiff).differentiable (by norm_num) x
  have dh : DifferentiableAt ℝ (fun u => H (axesBack A u)) x :=
    (bh.1.comp (axesBack A).contDiff).differentiable (by norm_num) x
  have dl := (G.lattice_bounds bf hc hC a n I).1.differentiable (by norm_num) x
  have mass : ContDiff ℝ 2 (fun u : InputVec b => t*‖u‖^2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have dm := mass.differentiable (by norm_num) x
  have fees (i) (_ : i ∈ I) := (G.fee_bound a n i).1.differentiable (by norm_num) x
  have fee_eq (i : TestIndex b m) : fderiv ℝ (G.fee a n i) x z =
      fderiv ℝ (Mod.penalty (Radial.join n)) (G.operator a i x) (G.operator a i z) := by
    have d := (Mod.penalty_smooth (E := Vec 4) (Radial.join_mem n)).differentiable (by norm_num)
    have e := (d _).hasFDerivAt.comp x (G.operator a i).hasFDerivAt
    rw [show fderiv ℝ (G.fee a n i) x = _ from e.fderiv,ContinuousLinearMap.comp_apply]
  have score : G.wallScore a n I (fun i => G.wallDelta A a J i z) x =
      (∑ i ∈ I, fderiv ℝ (G.fee a n i) x z) -
        ∑ i ∈ I \ J, (G.movingTest A a n i).force x z := by
    rw [wallScore,← sum_sdiff sub,← sum_sdiff sub,add_sub_right_comm,← sum_sub_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
    · simp only [wallDelta,ite_eq_right (mem_sdiff.mp hi).2,sub_apply,map_sub,fee_eq,
        MovingWall.force,movingTest,moving,add_sub_cancel]
    rw [wallDelta,ite_eq_left hi,fee_eq]
  rw [Physical.diff,physicalSystem,tilt,score]
  dsimp only
  rw [retained_sum (I \ J) (fun i => (G.movingTest A a n i).force x z)]
  unfold massive energyDelta
  rw [Function.comp_def,fderiv_fun_add dl dm,fderiv_fun_add dh dm,fderiv_fun_sub df dh]
  unfold lattice
  rw [fderiv_fun_add df (DifferentiableAt.fun_sum fees),fderiv_fun_sum fees]
  simp only [add_apply,sub_apply,_root_.sum_apply]
  ring

end Orient.Vib.Pinned.Net
