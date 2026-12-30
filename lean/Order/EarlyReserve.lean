import Order.PriceFibre

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

def early (a : Params) (j : ℕ) :=
  16*a.c₂*j*a.geometryBound^3 ≤ 1

theorem early_eventually (w : Window) (J : ℕ) :
    ∀ᶠ a in table w, 16 ≤ a.C ∧ ∀ j ≤ J, early a j := by
  apply table_iff.mpr
  refine .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => ?_
  have later := Concrete.after (by decide : 20 < 26) (fun h => 16*(J:ℝ)*(h 15)^3)
    (by intro h i hi x; simp [Function.update_of_ne (show 15 ≠ i by omega)])
  filter_upwards [later, knobs_large (by decide : 15 < 26) 0, knobs_large (by decide : 23 < 26) 16]
    with h rate geom large
  have pos : 0 < h 20 := lt_of_le_of_lt (by positivity) rate
  refine .of_forall fun _ _ _ => ⟨large.le, fun j hj => ?_⟩
  change 16*(h 20)⁻¹*j*(h 15)^3 ≤ 1
  rw [show 16*(h 20)⁻¹*j*(h 15)^3 = (h 20)⁻¹*(16*j*(h 15)^3) by ring,
    inv_mul_le_iff₀ pos, mul_one]
  refine le_trans ?_ rate.le
  gcongr

theorem early_reserve {r : Run} {j : ℕ} {B : Book} {p : Period} {X : Cloud}
    {N : ℕ → Finset Plane} (val : r.a.Valid) (cold : r.a.Cold)
    (res : Reserve r.a) (hq : r.a.analytic ≤ 1/100) (small : early r.a j)
    (enc : Encoding r j B) (eq : B.encode = encode r)
    (hx : r.admissible j p X) (net : Hierarchy p (step r j) (active r j p X) N) :
    let γ := precision r.a
    let b := B.encode γ j p X
    ∀ Q, OnPiece B r γ j p b Q →
      0 ≤ testReserve r j p X N (b.placed p (∫ x, x ∂Q)) 0 := by
  intro γ b Q hQ
  let Y := b.placed p (∫ x, x ∂Q)
  let d := failed p (r.spacing j) (r.a.tol j) X
  have count : nClean r j p X N ≤ j*W r j p X := by
    have each (i : ℕ) : ((clean r j p X N i).card:ℝ) ≤ W r j p X := by
      have sub : clean r j p X N i ⊆ active r j p X i :=
        fun _ h => (net.net i).sub (mem_filter.mp (mem_filter.mp h).1).1
      exact (Nat.cast_le.mpr (card_le_card sub)).trans (active_le r j p X i)
    unfold nClean
    exact (sum_le_sum fun i _ => each i).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
  obtain ⟨_, _, _, _, _, _, _, _, _, mean⟩ := (enc γ res.low res.high p).2 X hx
  obtain ⟨sep, _, _, _, _, _, wp, cost, _⟩ := mean Q hQ
  have area : covered p (r.spacing j) r.a.analytic Y ∅ ≤ (r.a.M j:ℝ)^2 :=
    Faces.covered_le (spacing_pos hx) hq val.2.2.1.le sep placed_domain hx.1
  have hg := zero_lt_one.trans_le res.geom
  have ew : b.W d = W r j p X := by
    unfold b
    rw [eq]
    unfold W Record.W
    rfl
  have bill : b.Wplus d ≤ r.a.geometryBound*lossAt r j p Y := by
    refine cost.trans (mul_le_mul_of_nonneg_left ?_ hg.le)
    unfold lossAt
    exact le_sub_iff_add_le.mpr (add_le_add_right area _)
  have charge : W r j p X ≤ r.a.geometryBound^2*lossAt r j p Y := by
    rw [← ew, pow_two, mul_assoc]
    exact wp.trans (mul_le_mul_of_nonneg_left bill hg.le)
  have loss : 0 ≤ lossAt r j p Y :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans ((active_le r j p X 0).trans charge))
      (pow_pos hg 2)
  have rate : 4*r.a.c₂*r.a.β*j*r.a.geometryBound^2 ≤ r.a.β*r.a.geometryBound⁻¹/4 := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by norm_num), le_div_iff₀ hg]
    unfold early at small
    linarith only [mul_le_mul_of_nonneg_right small cold.1.le]
  have cap := count.trans (mul_le_mul_of_nonneg_left charge (Nat.cast_nonneg _))
  have coeff : 0 ≤ 4*r.a.c₂*r.a.β :=
    mul_nonneg (mul_nonneg (by norm_num) cold.2.2.2.1.le) cold.1.le
  rw [testReserve, Nat.cast_zero, mul_zero, sub_zero, sub_nonneg]
  refine (mul_le_mul_of_nonneg_left cap coeff).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right rate loss

end Orient.Rec
