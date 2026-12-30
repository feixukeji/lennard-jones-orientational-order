import Orient.Rec.Hierarchy

noncomputable section
open Filter Set Real
namespace Orient.Rec

def precision (a : Params) := a.lam/300
def address (a : Params) := a.geometryBound * (1+log (1/precision a))
def coefficient (a : Params) := 2*a.C + 2*a.C*a.geometryBound + 2*address a

structure Reserve (a : Params) : Prop where
  geom : 1 ≤ a.geometryBound
  low : 0 < precision a
  high : precision a < 1
  log : 0 ≤ Real.log a.β
  frac : (a.c₀ + 12*a.c₂*a.geometryBound)*a.geometryBound ≤ a.geometryBound⁻¹/2
  localCost : 2*a.C+a.geometryBound ≤ a.β*a.geometryBound⁻¹/4
  overhead : coefficient a * hierarchyFactor a + Real.log a.β*a.geometryBound ≤ a.c₂*a.β

lemma clog_bound (β : ℝ) (h : 1 ≤ β) :
    (Nat.clog 2 (2*⌈β^2⌉₊):ℝ) ≤ 5+4*log β := by
  let n := 2*⌈β^2⌉₊
  have t := Nat.le_ceil (β^2)
  have q : 1 ≤ ⌈β^2⌉₊ := by exact_mod_cast (show (1:ℝ) ≤ ⌈β^2⌉₊ by nlinarith)
  have l := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < n by unfold n; omega)
  have z : (2:ℝ)^(Nat.clog 2 n).pred ≤ 2^2*β^2 := by
    refine le_trans (by exact_mod_cast l.le : (2:ℝ)^_ ≤ n) ?_
    unfold n
    push_cast
    nlinarith [Nat.ceil_lt_add_one (sq_nonneg β)]
  have p := log_le_log (by positivity) z
  have b : 0 < β := by linarith
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow] at p
  push_cast at p
  have m : (Nat.clog 2 n:ℝ) ≤ (Nat.clog 2 n).pred+1 := by
    exact_mod_cast show Nat.clog 2 n ≤ (Nat.clog 2 n).pred+1 by rw [Nat.pred_eq_sub_one]; omega
  have v := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n).pred)
  change (Nat.clog 2 n:ℝ) ≤ _
  linarith [log_two_lt_d9]

lemma reserve (w : Window) : ∀ᶠ a in table w, Reserve a := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  have f := Concrete.after (by decide : 16 < 26) (fun h => 4*(h 15)^2)
    (by intro h j hj x; simp [Function.update_of_ne (show 15 ≠ j by omega)])
  have g := Concrete.after (by decide : 20 < 26) (fun h => 48*(h 15)^3)
    (by intro h j hj x; simp [Function.update_of_ne (show 15 ≠ j by omega)])
  filter_upwards [f,g,knobs_large (by decide : 15 < 26) 1,
    knobs_large (by decide : 18 < 26) 1,knobs_large (by decide : 23 < 26) 1]
    with h hf hg hG ht hc
  let a := sample w q η L Ct ct h 0 0
  let G := h 15
  have gp : 0 < G := one_pos.trans hG
  have tp : 0 < h 18 := by linarith
  have lp : 0 < precision a := show 0 < (h 18)⁻¹/300 by positivity
  have ls : precision a < 1 := by
    change (h 18)⁻¹/300 < 1
    linarith [inv_le_one_of_one_le₀ ht.le]
  have c : 0 < a.C := one_pos.trans hc
  have hp : 0 ≤ coefficient a := by
    have t := log_nonneg (one_le_div lp |>.mpr ls.le)
    have u : 0 < a.geometryBound := gp
    unfold coefficient address
    positivity
  have cp : 0 < a.c₂ := inv_pos.mpr (lt_trans (by positivity) hg)
  let K := coefficient a * (7*G+100*(Nat.clog 2 a.B+1:ℝ)+1)
  let T := 4*coefficient a*G + G
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*G*(2*a.C+G)),
    Concrete.log_small K T a.c₂ cp] with β hβ hb hlog
  intro t _
  refine ⟨hG.le,lp,ls,log_nonneg hβ,?_,?_,?_⟩
  · have f₁ := inv_anti₀ (show 0 < 4*G^2 by positivity) hf.le
    have f₂ := inv_anti₀ (show 0 < 48*G^3 by positivity) hg.le
    change ((h 16)⁻¹ + 12*(h 20)⁻¹*G)*G ≤ G⁻¹/2
    refine (mul_le_mul_of_nonneg_right
      (add_le_add f₁ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f₂
        (by norm_num : (0:ℝ) ≤ 12)) gp.le)) gp.le).trans ?_
    field_simp
    linarith
  · change 2*a.C+G ≤ β*G⁻¹/4
    rw [← div_eq_mul_inv]
    field_simp
    linarith
  change coefficient a * (((Nat.clog 2 (2*(⌈β^2⌉₊*a.B^0)):ℝ)+2)*G +
    100*(Nat.clog 2 a.B+1:ℝ)+1) + log β*G ≤ a.c₂*β
  rw [pow_zero,mul_one]
  unfold K T at hlog
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (clog_bound β hβ) gp.le) hp]

end Orient.Rec
