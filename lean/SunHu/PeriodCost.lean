import SunHu.PeriodStability

/-! Uniform control of the positive part of the conditional grand
potential. The reference volume is just that of the observation square. -/
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Topology Finset Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Period

variable {p : Powers} {c : Cell} {β μ : ℝ} {Q : Measure Config} {U D : Window}

def expense (p : Powers) (R β μ : ℝ) (U D : Window) (X : Config) :=
  β*(Cutoff.energy p D X + pairs p R (D.points X) (U.points X) +
      correction p R D X - μ*(D.points X).card)

theorem expense_meas (p : Powers) (R β μ : ℝ) (U D : Window) :
    Measurable (expense p R β μ U D) := by
  have a := rsum U (X:=Prod.fst (α:=Config) (β:=Plane)) measurable_fst
    (f:=fun t y => imageV p R (t.2-y))
    ((image_meas p R).comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  have t := rsum D measurable_id
    (f:=fun X x => ∑ y ∈ U.points X, imageV p R (x-y)) a
  exact measurable_const.mul ((((energy_meas _ _).add t).add (correction_meas _ _ _)).sub
    (measurable_const.mul D.measurable_card))

theorem expense_identity (p : Powers) (β μ : ℝ) (d : Division c.W U D)
    {Y : Config} (out : ∀ x ∈ Y.1, x ∉ D.carrier)
    {k : ℕ} {x : Fin k → Plane} (i : Function.Injective x) (e : ∀ j, x j ∈ D.carrier) :
    expense p c.R β μ U D (Y.add x) = -exponent p c.R β μ U Y x := by
  have b := assembled D Y e
  have a := labels p D Y i e
  rw [fresh_out out] at a b
  have h := (d.points (Y.add x)).2.2
  rw [b.2] at h
  rw [expense,exponent,std,change,correction,a,b.1,card_im i,Fintype.card_fin,←h]
  ring

theorem InCell.expense_bound (data : InCell p β μ c Q) (s : Stationary Q)
    (d : Division c.W U D) :
    let G := fun X : Config => max (expense p c.R β μ U D (X.inn c.W.carrier)) 0
    Integrable G Q ∧ (∫ X, G X ∂Q) ≤ (size D).toReal := by
  intro G
  let := s.prob
  let F (X) := ENNReal.ofReal (expense p c.R β μ U D X)
  have m : Measurable F := (expense_meas _ _ _ _ _ _).ennreal_ofReal
  have b : (∫⁻ X, F (X.inn c.W.carrier) ∂Q) ≤ size D := by
    have k := data.transfer d m (measurable_const (a:=size D))
      (measurable_const (a:=(0:ℝ≥0∞))) (by
        intro Y sub
        let f := newD p c.R β μ U Y
        have t := mass_empty D (f:=f) (empty_new p β μ c.R U Y)
        have bound : put F D Y f ≤ size D := by
          apply mass_mono
          intro n x i h
          have out (z) (m : z ∈ Y.1) := Set.disjoint_left.mp d.disjoint (sub m)
          unfold F
          rw [expense_identity p β μ d out i h]
          let v := exponent p c.R β μ U Y x
          change ENNReal.ofReal (exp v) * ENNReal.ofReal (-v) ≤ 1
          apply (mul_le_mul_right (ENNReal.ofReal_le_ofReal
            (show -v ≤ exp (-v) by linarith [add_one_le_exp (-v)])) _).trans
          rw [←ENNReal.ofReal_mul (exp_pos _).le,←exp_add,add_neg_cancel,exp_zero,
            ENNReal.ofReal_one]
        apply bound.trans
        apply le_add_right
        unfold put
        rw [mass_mul_const _ _ (size_ne D)]
        exact le_mul_of_one_le_left' t)
    simpa only [lintegral_const,measure_univ,mul_one,add_zero] using k
  have t := integrable_toReal_of_lintegral_ne_top
    (m.comp (Config.measurable_inn c.W.borel)).aemeasurable (ne_top_of_le_ne_top (size_ne _) b)
  have i : Integrable G Q := by simpa only [G,F,Function.comp_def,ENNReal.toReal_ofReal'] using t
  refine ⟨i,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (f:=G) (ae_of_all _ fun _ => le_max_right _ _) i.aestronglyMeasurable]
  apply ENNReal.toReal_mono (size_ne D)
  simpa [F,G] using b

end SunHu.Period

