import Order.GraphRows
import Orient.Vib.Mod.LongWall

/-! Arbitrary subsets of long walls. The same random majorant applies
to every unit vector supported at the given free site. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q r : ℝ} (G : Net b p y l q)
    {m : ℕ} {a : Params}

def singleSite (i : Fin b.free) (v : InputVec b) :=
  ∀ j, i ≠ j → (flatten b).symm v j = 0

def wallDrive (a : Params) (n : ℕ) (S : Finset (TestIndex b m)) (z v : InputVec b) :=
  ∑ w ∈ S, fderiv ℝ (G.fee a n w) z v

lemma fee_force (a : Params) (n : ℕ) (w : TestIndex b m) (z v : InputVec b) :
    |fderiv ℝ (G.fee a n w) z v| ≤ G.strength a n w z * ‖G.operator a w v‖ := by
  have d := (Mod.penalty_smooth (E := Vec 4) (Radial.join_mem n)).differentiable (by norm_num)
  have e := (d _).hasFDerivAt.comp z (G.operator a w).hasFDerivAt
  rw [show fderiv ℝ (G.fee a n w) z = _ from e.fderiv]
  exact Mod.penalty_force (Radial.join_mem n) _ _

lemma long_wall (hb : 0 < a.b) (ht : 0 < a.β) (hβ : 768 ≤ a.b^2*a.β)
    {I : Finset (TestIndex b m)} (chart : ∀ w ∈ I, G.chartAt (G.root w.1) (8*2^w.2.1.val))
    {i : Fin b.free} {v : InputVec b} (h : singleSite i v) (hv : ‖v‖ ≤ 1)
    (n : ℕ) (hr : 0 < r) (S : Finset (TestIndex b m)) (sub : S ⊆ I)
    (hs : ∀ j ∈ S, r ≤ (2:ℝ)^j.2.1.val) (z : InputVec b) :
    G.wallDrive a n S z v ^ 2 ≤ (r^6)⁻¹ * G.rowCost a n 3 I i z ^ 2 := by
  let f (w : TestIndex b m) := fderiv ℝ (G.fee a n w) z v
  have eq : ∑ w ∈ S, f w = ∑ w ∈ S ∩ G.incident i m, f w := by
    refine (sum_subset inter_subset_left ?_).symm
    intro w hw miss
    have off : G.operator a w v = 0 := by
      rw [← map_zero (G.operator a w)]
      refine G.operator_congr a w fun j hj => ?_
      rw [map_zero,h j (by rintro rfl; exact miss (mem_inter.mpr ⟨hw,hj⟩))]
      rfl
    have le := G.fee_force a n w z v
    rw [off,norm_zero,mul_zero] at le
    exact abs_nonpos_iff.mp le
  have small : S ∩ G.incident i m ⊆ G.incident i m ∩ I := by
    intro w hw
    exact mem_inter.mpr ⟨(mem_inter.mp hw).2,sub (mem_inter.mp hw).1⟩
  have u : r^3 * |∑ w ∈ S, f w| ≤ G.rowCost a n 3 I i z := by
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [mul_sum]
    unfold rowCost
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg small
      (fun j _ _ => mul_nonneg (by positivity) (G.strength_nn _ _ j _)))
    apply sum_le_sum
    intro w hw
    have live := (mem_inter.mp hw).1
    exact mul_le_mul (pow_le_pow_left₀ hr.le (hs w live) 3)
      ((G.fee_force a n w z v).trans (mul_le_of_le_one_right (G.strength_nn _ _ _ _)
        (G.unit_operator hb ht hβ w (chart w (sub live)) hv))) (abs_nonneg _) (by positivity)
  have power := pow_le_pow_left₀ (by positivity) u 2
  rw [mul_pow,sq_abs,← pow_mul] at power
  rw [le_inv_mul_iff₀ (by positivity)]
  exact power

theorem long_wall_budget :
    ∃ K > 0, ∀ {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
      {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ},
      G.bounds false c C F → 0 < c → 0 < C → 0 < a.b → 0 < a.β →
      1 ≤ c*a.b^2/18432*a.β → 768 ≤ a.b^2*a.β →
      (∀ w ∈ I, G.chartAt (G.root w.1) (8*2^w.2.1.val)) →
      ∀ P : MassPath (G.lattice F a n I), 0 < t → ∀ i : Fin b.free, ∀ r, 0 < r →
      ∃ f, Budget (probability (P.energy t)) f (K/r^6) ∧
      ∀ v, singleSite i v → ‖v‖ ≤ 1 → ∀ S ⊆ I, (∀ j ∈ S, r ≤ (2:ℝ)^j.2.1.val) →
      ∀ z, G.wallDrive a n S z v ^ 2 ≤ f z := by
  obtain ⟨K,hK,H⟩ := row_budget 3 (by decide : 2 ≠ 0)
  refine ⟨K,hK,?_⟩
  intro b p y l q c C t F G m I a n bound hc hC hb hβ rate big chart P ht i r hr
  rw [div_eq_inv_mul]
  exact ⟨_,(H bound hc hC hb hβ rate chart P ht i).mul (by positivity),fun _ h hv =>
    G.long_wall hb hβ big chart h hv n hr⟩

end Orient.Vib.Pinned.Net
