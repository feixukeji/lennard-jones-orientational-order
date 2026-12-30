import Orient.Vib.Fin.Marginal
import Orient.Vib.Fin.Fiber

/-! A wall may have rank smaller than its nominal dimension. Work in
orthonormal coordinates on its actual range. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace Orient.Vib.FinVol

variable {d k : ℕ} {K : Vec d → ℝ} {P : Measure (Vec d)}
  {L : Vec d →L[ℝ] Vec k} {c b : ℝ}

def coord (L : Vec d →L[ℝ] Vec k) (i : Fin k) := (EuclideanSpace.proj i).comp L

structure WallChart (P : Measure (Vec d)) (L : Vec d →L[ℝ] Vec k) (c : ℝ) where
  dim : k ≤ 4
  center : ∀ l : Vec k →L[ℝ] ℝ, (∫ u, l (L u) ∂P) = 0
  n : ℕ
  f : Vec k → Ensemble n
  A : ℝ
  full : Joint f 0
  removed : Joint f (fun x => Radial.cut c ‖x‖)
  law : P.map L = volume.withDensity
    (fun x => ENNReal.ofReal (prob (fun y => A-(f y).value) x))

namespace WallChart
variable (q : WallChart P L c)

def V (x : Vec k) := q.A-(q.f x).value

lemma convex (tr : MidpointTransport) : ConvexOn ℝ univ q.V := by
  simpa only [sub_zero] using! q.full.marginal tr q.A

lemma integrate (tr : MidpointTransport) {g : Vec k → ℝ} (m : Measurable g) :
    (∫ u, g (L u) ∂P) = ∫ x, g x * prob q.V x := by
  have cv := continuousOn_univ.mp ((q.convex tr).continuousOn isOpen_univ)
  have v : Measurable (fun x => ENNReal.ofReal (prob q.V x)) :=
    cv.neg.rexp.measurable.ennreal_ofReal
  rw [← integral_map L.continuous.measurable.aemeasurable m.aestronglyMeasurable,q.law]
  change (∫ x, g x ∂volume.withDensity (fun x => ENNReal.ofReal (prob q.V x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul v (.of_forall fun _ =>
    ENNReal.ofReal_lt_top)]
  simp only [prob,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,mul_comm]

lemma integrable_iff (tr : MidpointTransport) {g : Vec k → ℝ} (m : Measurable g) :
    Integrable (fun u => g (L u)) P ↔ Integrable (fun x => g x * prob q.V x) := by
  have cv := continuousOn_univ.mp ((q.convex tr).continuousOn isOpen_univ)
  have v : Measurable (fun x => ENNReal.ofReal (prob q.V x)) :=
    cv.neg.rexp.measurable.ennreal_ofReal
  refine (integrable_map_measure m.aestronglyMeasurable L.continuous.measurable.aemeasurable).symm.trans ?_
  rw [q.law]
  change Integrable g (volume.withDensity (fun x => ENNReal.ofReal (prob q.V x))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul' v (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [prob,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,mul_comm]

lemma marginal (tr : MidpointTransport) (hk : SmoothEnergy K) (hp : Boltzmann K P) :
    Marginal q.V := by
  have := hp.1
  refine ⟨q.convex tr,?_,?_⟩
  · simpa using (q.integrate tr (g := fun _ => 1) measurable_const).symm
  intro l
  have m := l.continuous.measurable
  refine ⟨?_,(q.integrate tr m).symm.trans (q.center l)⟩
  have g : Integrable (fun u => l (L u)) P :=
    (l.comp L).integrable_comp ((gibbs_second hk hp).integrable (by norm_num))
  exact (q.integrable_iff tr m).mp g

include q in
lemma tail (bl : BrascampLieb) (hk : SmoothEnergy K) (hp : Boltzmann K P)
    (hb : 0 ≤ b) (dual : ∀ i x v, (coord L i v)^2 ≤ b*fderiv ℝ (fderiv ℝ K) x v v)
    {r : ℝ} (hr : 0 < r) :
    P.real {u | r ≤ ‖L u‖} ≤ 8*exp (-(r/3)^2/(2*b)) := by
  have := hp.1
  let F := fun i => {u | r/3 ≤ |coord L i u|}
  have sub : {u | r ≤ ‖L u‖} ⊆ ⋃ i, F i := by
    intro u hu
    rw [mem_iUnion]
    by_contra! h
    have a (i : Fin k) : (L u i)^2 ≤ (r/3)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge (h i)) _
    have z := Finset.sum_le_sum (s := Finset.univ) fun i _ => a i
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at z
    have w := pow_le_pow_left₀ hr.le (show r ≤ ‖L u‖ from hu) 2
    rw [EuclideanSpace.norm_sq_eq] at w
    simp only [Real.norm_eq_abs,sq_abs] at w
    nlinarith [mul_le_mul_of_nonneg_right
      (show (k:ℝ) ≤ 4 by exact_mod_cast q.dim) (sq_nonneg (r/3))]
  have p (i : Fin k) : P.real (F i) ≤ 2*exp (-(r/3)^2/(2*b)) :=
    linear_tail bl hk hp (coord L i) hb (dual i) (q.center (EuclideanSpace.proj i))
      (by positivity)
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun i _ => p i).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  gcongr
  linarith [show (k:ℝ) ≤ 4 by exact_mod_cast q.dim]

lemma restrict (tr : MidpointTransport) {s : Set (Vec k)} (hs : MeasurableSet s)
    {g : Vec k → ℝ} (m : Measurable g) :
    (∫ u in L ⁻¹' s, g (L u) ∂P) = ∫ x in s, g x * prob q.V x := by
  have w := q.integrate tr (m.indicator hs)
  simp_rw [← indicator_mul_left,← indicator_comp_right] at w
  rw [integral_indicator (hs.preimage L.continuous.measurable),integral_indicator hs] at w
  exact w

include q in
theorem moment (tr : MidpointTransport) (bl : BrascampLieb) (hk : SmoothEnergy K)
    (hp : Boltzmann K P) (hc : 3/4 < c) (e : c < 1) (hb : 0 ≤ b)
    (dual : ∀ i x v, (coord L i v)^2 ≤ b*fderiv ℝ (fderiv ℝ K) x v v)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u => exp (Radial.cut c ‖L u‖/2)) {u | r ≤ ‖L u‖} P ∧
    (∫ u in {u | r ≤ ‖L u‖}, exp (Radial.cut c ‖L u‖/2) ∂P) ≤
      exp (dimensionCost k)*2^k * (8*exp (-(r/2/3)^2/(2*b))) := by
  let s := {x : Vec k | r ≤ ‖x‖}
  let E := {x : Vec k | r/2 ≤ ‖x‖}
  have hs : MeasurableSet s := measurableSet_le measurable_const continuous_norm.measurable
  have he : MeasurableSet E := measurableSet_le measurable_const continuous_norm.measurable
  let g := fun x : Vec k => exp (Radial.cut c ‖x‖/2)
  have m : Measurable g :=
    (((Radial.smooth e).continuous.comp continuous_norm).div_const (2:ℝ)).rexp.measurable
  have a := (q.marginal tr hk hp).wall_moment hc e (q.removed.marginal tr q.A) r
  constructor
  · have w := q.integrable_iff tr (m.indicator hs)
    simp_rw [← indicator_mul_left,← indicator_comp_right] at w
    rw [integrable_indicator_iff (hs.preimage L.continuous.measurable),
      integrable_indicator_iff hs] at w
    exact w.mpr a.1
  refine (q.restrict tr hs m).trans_le (a.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have u := q.restrict tr he (g := fun _ => 1) measurable_const
  simp only [one_mul,setIntegral_one_eq_measureReal] at u
  exact u.symm.trans_le (q.tail bl hk hp hb dual (half_pos hr))

end WallChart
end Orient.Vib.FinVol
