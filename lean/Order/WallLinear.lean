import Order.WallForces
import Order.WallSwitch
import Order.GraphTangent

/-! Restore the whole linear wall sum, including the omitted indices. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q c C t K : ℝ} {G : Net b p y l q}
    {F : b.Space → ℝ} {a : Params} {n m : ℕ} {I J : Finset (TestIndex b m)}

def wallLinear (G : Net b p y l q) (A : Frames b) (a : Params) (n : ℕ)
    (I : Finset (TestIndex b m)) (z : InputVec b) :=
  ∑ i ∈ I, G.linearFee A a n i z

theorem restore_walls (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (hb : 0 < a.b) (hβ : 0 < a.β)
    (size : 1 ≤ a.b^2*a.β) (chart : ∀ i ∈ I, G.chartAt (G.root i.1) (8*2^i.2.1.val))
    (str : ∀ i ∈ I, Budget (probability (P.energy t)) (fun z => G.strength a n i z ^ 2)
      (wallPrice a c t K i))
    (A : Frames b) (sub : J ⊆ I) (f : TestIndex b m → ℝ) (hn : ∀ i ∈ I, 0 ≤ f i)
    (dual : ∀ i ∈ I, ∀ z, ‖(G.physicalOp A a i-G.operator a i) z‖^2 ≤
      f i*G.gradient false ((flatten b).symm z)) :
    let μ := probability (P.energy t)
    Integrable (G.wallResponse A a n I J) μ ∧ Integrable (G.wallLinear A a n I) μ ∧
    (∫ z, G.wallResponse A a n I J z ∂μ) + (∫ z, G.wallLinear A a n I z ∂μ) ≤
      (K+256/c)*J.card + (1+4/c)*(∑ i ∈ I, damping a c t i*(‖G.wallBase A a i‖^2 + f i)) := by
  intro μ
  have hp := probability_gibbs (P.regular ht)
  have : IsProbabilityMeasure μ := hp.1
  have integrable (i) (hi : i ∈ I) := G.switch_integrable A a n i (μ := μ)
    (gibbs_second (P.regular ht) hp) (str i hi).1
  have linear : Integrable (G.wallLinear A a n I) μ :=
    integrable_finsetSum _ fun i hi => (integrable i hi).2
  let u := fun (i : TestIndex b m) z => G.fee a n i z + G.linearFee A a n i z
  let cost (i) := damping a c t i*(‖G.wallBase A a i‖^2+f i)
  have each (i) (hi : i ∈ J) : Budget μ (u i) (K+256/c+(1+4/c)*cost i) := by
    have mem := sub hi
    have s := str i mem
    rw [damping_sq] at s
    have lin := contrast_moment bound hc hC P ht _ (hn i mem) (dual i mem)
    have norm := field_energy bound hc hC P ht hb hβ size i (chart i mem)
    have int : Integrable (u i) μ := (integrable i mem).1.add (integrable i mem).2
    unfold cost
    rw [← mul_assoc]
    exact triple_budget (f := G.strength a n i) (g := fun z => ‖G.operator a i z‖)
      (h := fun z => ‖(G.physicalOp A a i-G.operator a i) z‖) hc (damping_pos a c t i)
      (damping_le hc ht hβ i) s norm lin int le_rfl fun z =>
        (add_le_add (le_abs_self _) (le_abs_self _)).trans (G.switch_bound A a n i z)
  have pay := Budget.sum each
  have eq : (fun z => ∑ i ∈ J, u i z) =
      fun z => G.wallResponse A a n I J z + G.wallLinear A a n I z := by
    funext z
    rw [G.switch_eq A a n sub,wallLinear]
    unfold u
    ring
  rw [eq] at pay
  have response : Integrable (G.wallResponse A a n I J) μ := by
    simpa only [Pi.sub_def,add_sub_cancel_right] using pay.1.sub linear
  refine ⟨response,linear,?_⟩
  rw [← integral_add response linear]
  refine pay.2.trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (J.card:ℝ),← mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub ?_) (by positivity))
  intro i hi _
  exact mul_nonneg (damping_pos _ _ _ _).le (add_nonneg (sq_nonneg _) (hn i hi))

end Orient.Vib.Pinned.Net
