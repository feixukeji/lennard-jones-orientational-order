import Order.ChangeField
import Order.EdgeBudget

/-! Value and relative-entropy costs for changing the zero-bit
correction on the same torus. The estimate is uniform in the number
of active scales and the wall regularization. -/
noncomputable section
open LJ Filter MeasureTheory Real
namespace Orient.Vib.Mod
open Concrete FinVol Cpl

variable {M : ℕ} {a : Params} {U W : Correction} {x c C δ : ℝ}

lemma Valid.model_budget (p : Valid a U x c C M) (hm : 0 < M) (k n : ℕ) :
    Budget (model a M U k n x).P
      (fun z => sites M + edges ((pack M).symm z)) ((1+6/c)*sites M) := by
  have t : 0 < startMass M := by unfold startMass; positivity
  have h := p.edge_budget k n t
  have := probability (p.homogeneous k n).toWeight t
  have g : Budget (measure (regularBase a U k x n (M := M)) (startMass M))
      (fun _ => sites M) (sites M) :=
    ⟨integrable_const _,by simp⟩
  rw [(p.model_eq hm k n).1.2,add_mul,one_mul]
  exact g.add h

lemma model_difference (p : Valid a U x c C M) (q : Valid a W x c C M)
    (hm : 0 < M) (k n : ℕ)
    (site_le : |site a U x-site a W x| ≤ a.geometryBound*δ)
    (smooth_le : ∀ u : Field M,
      |smoothEnergy a U x u-smoothEnergy a W x u| ≤ a.geometryBound*δ*edges u)
    (z : Vec (dim M)) :
    |(model a M U k n x).K z - (model a M W k n x).K z| ≤
      a.geometryBound*δ*(sites M+edges ((pack M).symm z)) := by
  rw [(p.model_eq hm k n).1.1,(q.model_eq hm k n).1.1,potential,potential,
    sub_sub_sub_comm,add_sub_add_right_eq_sub,continued,continued,add_sub_add_right_eq_sub,
    offset,offset,← mul_sub]
  refine (abs_sub _ _).trans ?_
  have s : 0 ≤ sites M := sq_nonneg _
  rw [abs_mul,abs_of_nonneg s]
  exact (add_le_add (smooth_le _) (mul_le_mul_of_nonneg_left site_le s)).trans_eq (by ring)

def changePrice (a : Params) (c : ℝ) := a.geometryBound*(1+6/c)

theorem correction_remainders (w : Window) :
    ∃ c > 0, ∀ᶠ a in table w, ∀ U W L H, Regular a.η L U → Regular a.η H W →
      PlaneNorm a.η U a.normBudget → PlaneNorm a.η W a.normBudget → 0 ≤ a.normBudget →
      ∀ δ, 0 ≤ δ → PlaneNorm a.η (U-W) δ → ∀ M ≥ 4, ∀ k n, ∀ x ∈ FinVol.interval a.w,
      let P := model a M U k n x
      let Q := model a M W k n x
      let B := changePrice a c * sites M * δ
      P.Remainder Q 0 B ∧ Q.Remainder P 0 B ∧ |P.value-Q.value| ≤ B := by
  obtain ⟨c,C,lo,_,form⟩ := complete_forms w
  refine ⟨c,lo,?_⟩
  filter_upwards [form,change_field w,difference_site w] with a val field site'
  intro U W L H h g u v budget δ hd norm M hm k n x hx P Q B
  have p := val U L h u x hx M hm
  have q := val W H g v x hx M hm
  have m : 0 < M := by omega
  have lower : a.η < x := by linarith [p.margin.gap,p.margin.eta]
  have st := site' U W L H _ h g u v budget δ hd norm x lower
  have diff := model_difference p q m k n
    ((le_add_of_nonneg_right (abs_nonneg _)).trans st)
    (fun y => (field.2 _ _ _ _ h g _ hd norm x hx y 0).1)
  have pos := mul_nonneg field.1 hd
  have arith : a.geometryBound*δ*((1+6/c)*sites M) = B := by unfold B changePrice; ring
  have d : P.Remainder Q 0 B := by
    refine ⟨_,((p.model_budget m k n).mul pos).mono arith.le,?_⟩
    intro z
    rw [zero_mul,add_zero,← neg_sub]
    exact (neg_le_abs _).trans (diff z)
  have e : Q.Remainder P 0 B := by
    refine ⟨_,((q.model_budget m k n).mul pos).mono arith.le,?_⟩
    intro z
    rw [zero_mul,add_zero]
    exact (le_abs_self _).trans (diff z)
  exact ⟨d,e,abs_le.mpr (by constructor <;> linarith [P.lower Q d,Q.lower P e])⟩

end Orient.Vib.Mod
