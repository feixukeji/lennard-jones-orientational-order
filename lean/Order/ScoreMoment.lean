import Order.WallScore

/-! Integrability of the differentiated wall sum, and the first
moment of its Brascamp--Lieb bound. -/
noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)
    {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ}
    {μ : Measure (InputVec b)}

lemma score_L2 (D : TestIndex b m → Vec 4)
    (h : ∀ i ∈ I, Integrable (fun z => G.strength a n i z ^ 2) μ) :
    MemLp (G.wallScore a n I D) 2 μ := by
  have sm := (Mod.penalty_smooth (E := Vec 4) (Radial.join_mem n)).continuous_fderiv
    (by norm_num)
  unfold wallScore
  refine memLp_finsetSum I fun i hi => ?_
  let f (z) := fderiv ℝ (Mod.penalty (Radial.join n)) (G.operator a i z) (D i)
  have ct : Continuous f := (sm.comp (G.operator a i).continuous).clm_apply continuous_const
  refine (memLp_two_iff_integrable_sq ct.aestronglyMeasurable).mpr ?_
  refine ((h i hi).mul_const (‖D i‖^2)).mono_nonneg (ct.pow _).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun z => ?_)
  rw [← sq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (Mod.penalty_force (Radial.join_mem n) _ _) _

lemma score_cost {price : TestIndex b m → ℝ} (D : TestIndex b m → Vec 4)
    (h : ∀ i ∈ I, Budget μ (G.strength a n i) (price i)) :
    Budget μ (G.scoreCost a n I D) (∑ i ∈ I, 2*price i*‖D i‖^2) := by
  unfold scoreCost
  refine Budget.sum (F := fun i z => 2*G.strength a n i z*‖D i‖^2) fun i hi => ?_
  convert (h i hi).mul (by positivity : 0 ≤ 2*‖D i‖^2) using 1
  · funext z
    ring
  ring

def wallPrice (a : Params) (c t B : ℝ) (i : TestIndex b m) :=
  B*exp (-((c+t/6)*a.b^2/18432)*a.β*2^i.2.1.val)

theorem score_moment :
    ∃ B > 0, ∀ {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
      {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ},
      G.bounds false c C F → 0 < c → 0 < C → 0 < a.b → 0 < a.β →
      (∀ i ∈ I, G.chartAt (G.root i.1) (8*2^i.2.1.val)) →
      ∀ P : MassPath (G.lattice F a n I), 0 < t → ∀ D : TestIndex b m → Vec 4,
      let μ := probability (P.energy t)
      MemLp (G.wallScore a n I D) 2 μ ∧
        Budget μ (G.scoreCost a n I D) (∑ i ∈ I, 2*wallPrice a c t B i*‖D i‖^2) := by
  obtain ⟨B,hB,first⟩ := strong_wall (by decide : 1 ≠ 0)
  obtain ⟨_,_,second⟩ := strong_wall (by decide : 2 ≠ 0)
  refine ⟨B,hB,?_⟩
  intro b p y l q c C t F G m I a n bound hc hC hb hβ ok P ht D μ
  refine ⟨G.score_L2 D (fun i hi => (second bound hc hC hb hβ P ht i hi (ok i hi)).1),
    G.score_cost D ?_⟩
  intro i hi
  have pay := first bound hc hC hb hβ P ht i hi (ok i hi)
  simp only [pow_one] at pay
  exact pay

end Orient.Vib.Pinned.Net
