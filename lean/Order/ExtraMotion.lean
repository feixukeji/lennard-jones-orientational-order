import Order.ExtraForce
import Order.ExtraBudget
import Order.ForceCombine

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

lemma missing_valid {b : Record} {p : Period} {y : b.Space} {l q t T : ℝ}
    (G : Net b p y l q) (hl : 0 < l) (hi : l ≤ 1) (hq : q ≤ 1/100) (tc : TightCoverage q)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (card : (b.placed p y).card = b.fixed+b.free)
    (ht : p.L ≤ 16*t) (R : ℝ) (hT : 1 ≤ T) (v : Copies b) (k : ℕ) :
    (G.missing v R t T k).valid p y (T*2^k) := by
  intro e h
  obtain ⟨he,miss,len⟩ := (mem_filter.mp h)
  have scale : 1 ≤ T*2^k := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ (by norm_num))
  have near : closePin p b y (T*2^k) e.1 ∧ closePin p b y (T*2^k) e.2 := by
    by_contra far
    obtain ⟨r,one,le,dist,depth⟩ :=
      G.far_room hl hi fixed pin ht (scale.trans len.1) len.2 far
    exact miss.not_ge (G.tag_coverage hl hq tc card one le he dist depth R)
  refine ⟨?_,len,near⟩
  change G.uncovered R t e ∈ Set.Icc (0:ℝ) 1
  have h₆ : (G.multiplicity R t e:ℝ) ≤ 6 := by exact_mod_cast miss.le
  unfold uncovered
  exact ⟨by linarith only [h₆],sub_le_self _ (by positivity)⟩

theorem extra_motion (w : Window) {c : ℝ} (hc : 0 < c) :
    ∃ B > 0, ∀ᶠ a in table w, ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
      {C t : ℝ} (G : Net b p y l a.analytic), l ≤ p.L → Buffered a p b y l →
      (b.placed p y).card = b.fixed+b.free → separated p a.η (b.placed p y) →
      b.K = univ.image (fun j => p.wrap (b.pin j)) → b.K.Nonempty →
      ∀ T ≥ (1:ℝ), ∀ N (S : ℕ → Shell b), (∀ k < N, (S k).valid p y (T*2^k)) →
      ∀ {F : b.Space → ℝ} {n m : ℕ} {I : Finset (TestIndex b m)},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      ∀ D : Frames b, let μ := probability (P.energy t)
      let H := extras a p y N S ∘ axesBack D
      Differentiable ℝ H ∧ Integrable H μ ∧ ∃ loss : InputVec b → ℝ, Integrable loss μ ∧
        (∀ z v, -fderiv ℝ H z v ≤ G.physicalCost D c t v/8+loss z) ∧
        (∫ z, loss z ∂μ) + |∫ z, H z ∂μ| ≤ B*b.fixed := by
  obtain ⟨K,hk,work⟩ := extra_work w
  obtain ⟨U,hu,dual⟩ := jump_dual w hk
  obtain ⟨V,hv,budget⟩ := jump_budget w hc hk
  let A := U*(2/c)
  have ap : 0 < A := by unfold A; positivity
  refine ⟨(2*A+1)*V,by positivity,?_⟩
  filter_upwards [work,dual,budget] with a cost gradient fee
  intro l mem b p y C t G low ok card sep fixed pin T hT N S valid F n m I bound hC P ht D μ H
  let J (z) := jumpBill K T N S (axesBack D z)
  have nn (z) : 0 ≤ J z := jumpBill_nn hk ..
  have pay : Budget μ J (V*b.fixed) :=
    fee l mem G low ok card sep fixed pin T hT N S valid bound hC P ht D
  obtain ⟨sm,est⟩ := cost T hT N S valid
  have diff : Differentiable ℝ H :=
    (sm.differentiable (by norm_num)).comp (axesBack D).differentiable
  have abs (x) : ‖H x‖ ≤ J x := (est _).1
  have int := pay.1.mono' diff.continuous.aestronglyMeasurable (.of_forall abs)
  have loss := pay.mul (by positivity : 0 ≤ 2*A)
  refine ⟨diff,int,_,loss.1,fun z v => ?_,?_⟩
  · have point : J v ≤ A*G.physicalCost D c t v :=
      ((gradient l mem G ok card sep fixed T hT N S valid (axesBack D v)).trans
        (mul_le_mul_of_nonneg_left (G.cost_gradient D hc ht v) hu.le)).trans_eq
        (mul_assoc _ _ _).symm
    have df := ((sm.differentiable (by norm_num) (axesBack D z)).hasFDerivAt.comp z
      (axesBack D).hasFDerivAt).fderiv
    rw [mul_assoc (2:ℝ) A]
    apply work_young (G.cost_positive D hc ht v) (mul_nonneg ap.le (nn z))
    rw [neg_sq,show fderiv ℝ H z = _ from df,ContinuousLinearMap.comp_apply]
    exact ((est _).2 _).trans ((mul_le_mul_of_nonneg_left point (nn z)).trans_eq
      (by ring))
  have h := (norm_integral_le_integral_norm (μ := μ) H).trans
    ((integral_mono int.norm pay.1 abs).trans pay.2)
  exact (add_le_add loss.2 h).trans_eq (by ring)

end Orient.Vib.Pinned.Net
