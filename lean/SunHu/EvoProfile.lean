import SunHu.EvoBatch
import SunHu.Channel

/-! §6.2 and §8.1. One family on a marked finite volume. The variable Z
includes the centre and the channel. In the intended application mother
is volume restricted to the torus times counting measure on marks. -/
open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal Classical
noncomputable section
namespace SunHu.Evo
open Cloud
variable {E Z : Type} [DecidableEq E] [MeasurableSpace E] [MeasurableSpace Z]

def Coordinate (f : Z → Cloud E → Cloud E → ℝ) :=
  ∀ (I J : Type) [Fintype I] [Fintype J],
    Measurable fun u : Z × (I → E) × (J → E) => f u.1 (pack u.2.1) (pack u.2.2)

structure Profile (E Z : Type) [DecidableEq E] [MeasurableSpace E] [MeasurableSpace Z] where
  mother : Measure E
  centres : Measure Z
  [finite : IsFiniteMeasure mother]
  [atomless : NullSingletonClass mother]
  [sfin : SFinite centres]
  rate : ℝ
  W : Cloud E → ℝ
  H : Cloud E → ℝ
  Hloc : Z → Cloud E → Cloud E → ℝ
  u : Z → Cloud E → Cloud E → ℝ
  v : Z → Cloud E → Cloud E → ℝ
  Γ : Z → Cloud E → Cloud E → ℝ
  gate : ℝ → ℝ
  rate_pos : 0 < rate
  mW : Measurable W
  mH : Measurable H
  mHloc : Coordinate Hloc
  mu : Coordinate u
  mv : Coordinate v
  mΓ : Coordinate Γ
  mg : Measurable gate
  gu : ∀ z c a, 0 ≤ u z c a
  gv : ∀ z c d, 0 ≤ v z c d
  gΓ : ∀ z c a, 0 ≤ Γ z c a
  gates : ∀ t, gate t ∈ Set.Icc (0:ℝ) 1
  common : ∀ z c a d, 0 < u z c a → 0 < v z c d →
    ∃ Q : ℝ, W (join c a) = Q * Γ z c a * exp (H (join c a)) ∧
      W (join c d) = Q * Γ z c d * exp (H (join c d))

attribute [instance] Profile.finite Profile.atomless Profile.sfin

namespace Profile
variable (p : Profile E Z)

def law := (gas p.mother).withDensity (fun x => ENNReal.ofReal (p.W x))
def old (z : Z) (c a : Cloud E) := p.u z c a * p.Γ z c a * exp (p.Hloc z c a)
def new (z : Z) (c d : Cloud E) := p.v z c d * p.Γ z c d * exp (p.Hloc z c d)
def Zo (z : Z) (c : Cloud E) := ∫ x, p.old z c x ∂gas p.mother
def Zn (z : Z) (c : Cloud E) := ∫ x, p.new z c x ∂gas p.mother
def ratio (z : Z) (c : Cloud E) := p.gate (p.Zn z c)/p.Zn z c
def error (z : Z) (c a : Cloud E) := p.H (join c a)-p.H c-p.Hloc z c a

def out (z : Z) (c a d : Cloud E) := ENNReal.ofReal
  (p.rate*p.u z c a*p.ratio z c*p.new z c d)
def back (z : Z) (c d a : Cloud E) := ENNReal.ofReal
  (p.rate*p.v z c d*p.ratio z c*p.old z c a*exp (p.error z c a - p.error z c d))

theorem old_nn (z : Z) (c a : Cloud E) : 0 ≤ p.old z c a :=
  mul_nonneg (mul_nonneg (p.gu _ _ _) (p.gΓ _ _ _)) (exp_pos _).le
theorem new_nn (z : Z) (c d : Cloud E) : 0 ≤ p.new z c d :=
  mul_nonneg (mul_nonneg (p.gv _ _ _) (p.gΓ _ _ _)) (exp_pos _).le
theorem zo_nn (z : Z) (c : Cloud E) : 0 ≤ p.Zo z c := integral_nonneg (p.old_nn _ _)
theorem zn_nn (z : Z) (c : Cloud E) : 0 ≤ p.Zn z c := integral_nonneg (p.new_nn _ _)
theorem ratio_nn (z : Z) (c : Cloud E) : 0 ≤ p.ratio z c :=
  div_nonneg (p.gates _).1 (p.zn_nn _ _)

theorem old_m : Coordinate p.old := by
  intro I J _ _
  exact ((p.mu _ _).mul (p.mΓ _ _)).mul (p.mHloc _ _).exp
theorem new_m : Coordinate p.new := by
  intro I J _ _
  exact ((p.mv _ _).mul (p.mΓ _ _)).mul (p.mHloc _ _).exp
theorem error_m : Coordinate p.error := by
  intro I J _ _
  exact ((p.mH.comp (join_meas (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd))).sub
      (p.mH.comp ((m_pack _).comp (measurable_fst.comp measurable_snd)))).sub (p.mHloc _ _)
theorem weights {f : Z → Cloud E → Cloud E → ℝ} (m : Coordinate f)
    (z : Z) (c : Cloud E) : Measurable (f z c) := by
  obtain ⟨w,e⟩ := choose_labels c
  rw [← e]
  apply from_labels
  intro J _
  exact (m _ J).comp ((measurable_const (a:=z)).prodMk
    ((measurable_const (a:=w)).prodMk measurable_id))

theorem zn_m (I : Type) [Fintype I] :
    Measurable (fun w : Z × (I → E) => p.Zn w.1 (pack w.2)) := by
  have q (u : Z × (I → E)) :
      p.Zn u.1 (pack u.2) = (∑' i : ℕ, (i.factorial:ℝ≥0∞)⁻¹ * ∫⁻ y,
        ENNReal.ofReal (p.new u.1 (pack u.2) (pack y)) ∂sect p.mother i).toReal := by
    have e := weights p.new_m u.1 (pack u.2)
    rw [Zn,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (p.new_nn _ _))
      e.aestronglyMeasurable,sector p.mother e.ennreal_ofReal]
  simp_rw [q]
  apply Measurable.ennreal_toReal
  apply Measurable.tsum
  intro i
  have h : Measurable (fun w : (Z × (I → E)) × (Fin i → E) =>
      ENNReal.ofReal (p.new w.1.1 (pack w.1.2) (pack w.2))) :=
    ((p.new_m I (Fin i)).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_ofReal
  exact measurable_const.mul h.lintegral_prod_right'

theorem ratio_m (I : Type) [Fintype I] :
    Measurable (fun w : Z × (I → E) => p.ratio w.1 (pack w.2)) :=
  (p.mg.comp (p.zn_m I)).div (p.zn_m I)

theorem out_m : M₄ p.out := by
  intro I J H _ _ _
  let Tr := Z × (I → E) × (J → E) × (H → E)
  have m : Measurable (fun w : Tr => (w.1,w.2.1,w.2.2.1)) := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp
      (measurable_snd.comp measurable_snd)))
  have n : Measurable (fun w : Tr => (w.1,w.2.1,w.2.2.2)) := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))
  have a := (p.mu I J).comp m
  have b := (p.new_m I H).comp n
  exact (((measurable_const.mul a).mul ((p.ratio_m I).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul b).ennreal_ofReal

theorem back_m : M₄ p.back := by
  intro I J H _ _ _
  let Tr := Z × (I → E) × (J → E) × (H → E)
  have m : Measurable (fun w : Tr => (w.1,w.2.1,w.2.2.1)) := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp
      (measurable_snd.comp measurable_snd)))
  have n : Measurable (fun w : Tr => (w.1,w.2.1,w.2.2.2)) := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp
      (measurable_snd.comp measurable_snd)))
  exact ((((measurable_const.mul ((p.mv _ _).comp m)).mul ((p.ratio_m I).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
      ((p.old_m _ _).comp n)).mul (((p.error_m _ _).comp n).sub
        ((p.error_m _ _).comp m)).exp).ennreal_ofReal


theorem chart_balance (z : Z) (c a d : Cloud E) :
    ENNReal.ofReal (p.W (join c a)) * p.out z c a d =
    ENNReal.ofReal (p.W (join c d)) * p.back z c d a := by
  rcases (p.gu z c a).eq_or_lt with x|x
  · simp [out,back,old,←x]
  rcases (p.gv z c d).eq_or_lt with y|y
  · simp [out,back,new,←y]
  obtain ⟨Q,h,g⟩ := p.common _ _ _ _ x y
  have a1 : 0 ≤ p.rate*p.u z c a*p.ratio z c*p.new z c d :=
    mul_nonneg (mul_nonneg (mul_nonneg p.rate_pos.le x.le) (p.ratio_nn _ _)) (p.new_nn _ _ _)
  have a2 : 0 ≤ p.rate*p.v z c d*p.ratio z c*p.old z c a*
      exp (p.error z c a - p.error z c d) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg p.rate_pos.le y.le)
      (p.ratio_nn _ _)) (p.old_nn _ _ _)) (exp_pos _).le
  rw [out,back,←ENNReal.ofReal_mul' a1,←ENNReal.ofReal_mul' a2,h,g,new,old]
  apply congrArg ENNReal.ofReal
  have eq : exp (p.H (join c a)) * exp (p.Hloc z c d) =
      exp (p.H (join c d)) * exp (p.Hloc z c a) * exp (p.error z c a-p.error z c d) := by
    rw [←exp_add,←exp_add,←exp_add]
    unfold error
    ring_nf
  linear_combination (Q*p.Γ z c a*p.rate*p.u z c a*p.ratio z c*p.v z c d*p.Γ z c d)*eq

theorem balance (c a d : Cloud E) :
    ENNReal.ofReal (p.W (join c a)) * group p.centres p.out c a d =
    ENNReal.ofReal (p.W (join c d)) * group p.centres p.back c d a := by
  rw [group,group,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun z => p.chart_balance z c a d

theorem dual [MeasurableEq E] [IsProbabilityMeasure p.law] {L S : ℝ}
    (u : Cloud.Bounded p.mother (group p.centres p.out) L)
    (v : Cloud.Bounded p.mother (group p.centres p.back) S) :
    Dual p.law u.rate v.rate := by
  let : IsProbabilityMeasure ((gas p.mother).withDensity fun x => ENNReal.ofReal (p.W x)) :=
    (inferInstance : IsProbabilityMeasure p.law)
  exact u.dual v p.mW.ennreal_ofReal p.balance

end Profile
end SunHu.Evo

