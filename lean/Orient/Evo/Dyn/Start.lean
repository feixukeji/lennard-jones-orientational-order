import Orient.Evo.Dyn.Install
import Orient.Evo.Dyn.Plain

noncomputable section
open LJ LJ.Local LJ.Exp Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j n : ℕ}

def base (r : Run) (p : Period) (X : Cloud) :=
  ENNReal.ofReal (p.weight r.a.w.m r.a.w.n r.a.β r.a.μ (points X) *
    Real.exp (r.U 0 p X) * hardFactor r.a.η p X)

def gasMass (r : Run) (p : Period) := p.raw r.a.w.m r.a.w.n r.a.β r.a.μ univ

def eval (r : Run) (j : ℕ) (p : Period) (f : Cloud → ℝ≥0∞) :=
  integrate (r.a.topBit j+1) p.domain (fun Y => ENNReal.ofReal (r.W j p Y) * f Y)

lemma marks_zero (x : Fin n → Plane) (w : Fin n → Word 0) : marks x w = bare x := by
  unfold marks bare
  refine Finset.image_congr fun i _ => Prod.ext rfl ?_
  exact Finset.eq_empty_of_forall_notMem fun _ h => Nat.not_lt_zero _ (mem_bits.mp h).choose

lemma central_cf {x : Fin n → Plane} (m : ∀ i, x i ∈ p.domain) :
    p.central (cf x) = range x :=
  inter_eq_left.mpr fun _ ⟨i,d⟩ => d ▸ m i

lemma zero_factor (s : Schedule r 0 p) (hu : r.a.Thin (r.U 0)) {x : Fin n → Plane}
    (hx : Function.Injective x) (m : ∀ i, x i ∈ p.domain)
    (w : Fin n → Word 0) (v : Fin n → Word (r.a.topBit 0+1)) :
    base r p (marks x w) * ENNReal.ofReal (freshWeight r 0 p (marks x v)) =
      ENNReal.ofReal (r.W 0 p (marks x v)) := by
  let X := marks x w
  let Y := marks x v
  have hard := marked_hard p r.a.η hx w v
  by_cases d : separated p r.a.η Y
  · have ok := marked_sector (p := p) (r := r) (j := 0) m v d
    have a := fresh_nonneg (s.gates 0 le_rfl) (s.minL 0 le_rfl) ok
    have u : r.U 0 p X = r.U 0 p Y := by
      rw [hu.2.1 p X,hu.2.1 p Y]
      simp only [X,Y,marks,Finset.image_image]
      rfl
    have card : Y.card = n :=
      (Finset.card_image_of_injective _ (tagged_inj hx v)).trans (by simp)
    have e : freshWeight r 0 p Y = r.bits 0 p Y Y := by
      simp [freshWeight,fresh,Run.bits]
    rw [base,← ENNReal.ofReal_mul' a,Period.weight,marked_points,central_cf m,
      ncard_range_of_injective hx,Nat.card_fin,hard,Run.W,Run.chem,Run.smooth,marked_points,
      Finset.range_zero,Finset.sum_empty,sub_zero,← Real.exp_add]
    rw [show (marks x v).card = n from card,
      show r.U 0 p (marks x w) = r.U 0 p (marks x v) from u,
      show freshWeight r 0 p (marks x v) = r.bits 0 p (marks x v) (marks x v) from e]
    ring_nf
  rw [base,hard,hard_zero s.η d,Run.W,hard_zero s.η d]
  simp

lemma zero_install (s : Schedule r 0 p) (hu : r.a.Thin (r.U 0)) (f : Cloud → ℝ≥0∞) :
    integrate 0 p.domain (fun X => base r p X * install r p 0 (liftTest f) X 0) = eval r 0 p f :=
  integrate_colours p (Nat.zero_le (r.a.topBit 0+1))
    (fun X => ENNReal.ofReal (freshWeight r 0 p X)) f (base r p)
    (fun Y => ENNReal.ofReal (r.W 0 p Y))
    fun _ _ hx m w _ => zero_factor s hu hx m w _

lemma initial_second (hu : r.a.Thin (r.U 0)) (hp : r.a.Linit ≤ p.L) :
    (initial r p).map Prod.snd = (gasMass r p)⁻¹ •
      thinned r.a.w r.a.β r.a.μ r.a.η p (r.U 0) := by
  have e := hu.2.2 p hp
  simp only [initial,e,↓reduceDIte,Measure.map_smul _ measurable_snd.aemeasurable,
    e.choose_spec.2.1,gasMass]

def thinWeight (r : Run) (p : Period) (S : Config) :=
  ENNReal.ofReal (p.weight r.a.w.m r.a.w.n r.a.β r.a.μ S *
    Real.exp (r.U 0 p (plain S p)) * hardFactor r.a.η p (plain S p))

lemma thin_apply (hm : Measurable (thinWeight r p)) {f : Cloud → ℝ≥0∞}
    (hf : Measurable fun S => f (plain S p)) :
    ∫⁻ S, f (plain S p) ∂thinned r.a.w r.a.β r.a.μ r.a.η p (r.U 0) =
      integrate 0 p.domain (fun X => base r p X * f X) := by
  change (∫⁻ S, f (plain S p) ∂(mQ p.domain).withDensity (thinWeight r p)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf,lintegral_mQ (hm.mul hf)]
  refine tsum_congr fun n => ?_
  unfold lI
  apply congrArg
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_injective n),
    ae_restrict_mem (measurableSet_lb (Fin n) p.domain_measurable)] with x hx m
  change thinWeight r p (cf x) * f (plain (cf x) p) = Dyn.total 0 (fun X => base r p X * f X) x
  simp only [Dyn.total,base,marks_zero,thinWeight,plain_cf hx (mem_lb.mp m)]
  have e : points (bare x) = cf x :=
    (marks_zero x (fun _ => Fin.elim0)) ▸ marked_points x (fun _ => (Fin.elim0 : Word 0))
  simp [e]

theorem initial_density (s : Schedule r 0 p) (hu : r.a.Thin (r.U 0))
    (hm : Measurable (thinWeight r p)) {f : Cloud → ℝ≥0∞}
    (hf : Measurable fun S => install r p 0 (liftTest f) (plain S p) 0) :
    expected r 0 p (liftTest f) = (gasMass r p)⁻¹ * eval r 0 p f := by
  let g := fun X => install r p 0 (liftTest f) X 0
  change (∫⁻ z, g (plain z.2 p) ∂initial r p) = _
  rw [← lintegral_map hf measurable_snd,initial_second hu (s.minL 0 le_rfl),
    lintegral_smul_measure,smul_eq_mul]
  exact congrArg (_ * ·) ((thin_apply (f := g) hm hf).trans (zero_install s hu f))

end Orient.Evo.Dyn
