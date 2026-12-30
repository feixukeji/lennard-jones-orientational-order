import SunHu.DefTaxes
import SunHu.Wall

/-! Alternatives in §5.2 for a single enlarged annulus. -/
open Real Filter
noncomputable section
namespace SunHu.Defect

def penalty := exp (-12) / 256
theorem penalty_pos : 0 < penalty := by unfold penalty; positivity

theorem wall_cost {x R : ℝ} (b : 8 ≤ R) (near : 1-2/R ≤ x) (ok : x < 1) :
    penalty*R^8 ≤ Wall.ψ x := by
  have r : 0 < R := by linarith
  have a : 2/R ≤ 1/4 := (div_le_iff₀ r).mpr (by linarith)
  have y : 0 < x-1/2 := by linarith
  have e : exp (-12) ≤ exp (-3/(x-1/2)) :=
    Real.exp_le_exp.mpr ((le_div_iff₀ y).mpr (by linarith))
  have h : (1-x)^8 ≤ (2/R)^8 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have v : 0 < 1-x := by linarith
  have z : (R/2)^8 ≤ 1/(1-x)^8 := by
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (R/2)^8)).trans
    rw [←mul_pow]
    have p : R/2*(2/R) = 1 := by field_simp
    rw [p,one_pow]
  rw [Wall.ψ,Wall.explicit (by linarith : 1/2 < x),Wall.back]
  apply le_trans _ (mul_le_mul e z (by positivity) (exp_pos _).le)
  unfold penalty
  exact le_of_eq (by ring)

theorem log_payment {K β R : ℝ} (kp : 0 ≤ K) (bp : 1 ≤ β)
    (b : (K+1)/penalty ≤ β) (r : β^2 ≤ R) :
    K*(1+log R)+β ≤ penalty*R^8 := by
  have u : 1 ≤ R := by nlinarith
  have p := zero_lt_one.trans_le u
  have s := (div_le_iff₀ penalty_pos).mp b
  have e : (K+1)*R ≤ β*penalty*R := mul_le_mul_of_nonneg_right s p.le
  have k : β ≤ R := by nlinarith
  have f : β*R ≤ R^8 := by
    apply (mul_le_mul_of_nonneg_right k p.le).trans
    rw [←sq]
    exact pow_le_pow_right₀ u (by norm_num)
  linarith [mul_le_mul_of_nonneg_left f penalty_pos.le,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p) kp]


theorem mean_cost {K lam E v t : ℝ} (kp : 0 < K) (lp : 0 < lam) (h : 1 ≤ t)
    (retained : lam/2 * t^((1:ℝ)/8) ≤ v)
    (test : v^2 ≤ K*(1+log t)*E) :
    lam^2/(256*K)*(1+log t) ≤ E := by
  have t0 := zero_lt_one.trans_le h
  have e := log_le_sub_one_of_pos (rpow_pos_of_pos t0 ((1:ℝ)/8))
  rw [log_rpow t0] at e
  have g := log_nonneg h
  have b : lam*(1+log t) ≤ 16*v := by
    linarith [mul_le_mul_of_nonneg_left e lp.le]
  have o := pow_le_pow_left₀ (by positivity) b 2
  have p : 0 < 1+log t := by positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ p
  linarith

theorem rotation_cost {K lam R E x y : ℝ} (kp : 0 < K) (lp : 0 < lam)
    (rp : 0 < R) (fail : lam/R < x) (osc : |x-y| ≤ lam/(2*R))
    (test : R^2*y^2 ≤ K*E) : lam^2/(256*K) ≤ E := by
  have b := (div_lt_iff₀ rp).mp fail
  have c := (le_div_iff₀ (by positivity)).mp ((le_abs_self _).trans osc)
  have k : lam ≤ 2*R*y := by linarith
  rw [div_le_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ lp.le k 2,sq_nonneg lam]

/-- The values available after recording the first failed test. E is
the local distortion or uncovered area. Debit consists of the charged
wall or exit weight. -/
inductive Test (K lam κ β R E address debit : ℝ) : Prop
| empty (hole : R^2 ≤ K*E) (len : address ≤ K)
| nontrivial (G : ℝ) (gap : 1 ≤ G) (loop : G ≤ K*E) (len : address ≤ K)
| first (x y : ℝ) (fail : lam/R < x) (osc : |x-y| ≤ lam/(2*R))
    (test : R^2*y^2 ≤ K*E) (len : address ≤ K)
| second (t v : ℝ) (dyadic : 1 ≤ t) (retained : lam/2*t^((1:ℝ)/8) ≤ v)
    (test : v^2 ≤ K*(1+log t)*E) (len : address ≤ K*(1+log t))
| last (x : ℝ) (close : 1-2/R ≤ x) (ok : x < 1)
    (reserved : Wall.ψ x ≤ debit) (len : address ≤ K*(1+log R))
| success (exit : κ*β ≤ debit) (len : address ≤ K)

def energyPrice (K lam : ℝ) := min (1/K) (lam^2/(256*K))
def gain (K lam κ c : ℝ) := min 1 (min (κ/2) (c*energyPrice K lam/8))

theorem gain_pos {K lam κ c : ℝ} (k : 0 < K) (l : 0 < lam) (r : 0 < κ)
    (g : 0 < c) : 0 < gain K lam κ c := by unfold gain energyPrice; positivity


theorem per_test {K lam κ c : ℝ} (k : 0 < K) (l : 0 < lam) (r : 0 < κ) (g : 0 < c) :
    ∀ᶠ β : ℝ in atTop, ∀ R E address debit : ℝ, β^2 ≤ R → 0 ≤ E → 0 ≤ debit →
      Test K lam κ β R E address debit →
      address + gain K lam κ c*β ≤ c/4*β*E + debit := by
  let d := energyPrice K lam
  let h := gain K lam κ c
  have dp : 0 < d := by unfold d energyPrice; positivity
  have a : h ≤ c*d/8 := (min_le_right _ _).trans (min_le_right _ _)
  have b : h ≤ κ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have o : h ≤ 1 := min_le_left _ _
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop ((K+1)/penalty),
    eventually_ge_atTop (2*K/κ),eventually_ge_atTop (8*K/(c*d))]
    with β bt bp be ae R E address debit br nn np tag
  have βp : 0 < β := by linarith
  have rb : 8 ≤ R := by nlinarith
  have rp : 0 < R := by linarith
  have pay (X : ℝ) (xh : 1 ≤ X) (en : d*X ≤ E) (len : address ≤ K*X) :
      address + h*β ≤ c/4*β*E + debit := by
    have x : 0 < X := by linarith
    have j := (div_le_iff₀ (mul_pos g dp)).mp ae
    have f := mul_le_mul_of_nonneg_right j x.le
    have u := mul_le_mul_of_nonneg_right a βp.le
    have t := mul_le_mul_of_nonneg_left en (mul_pos g βp).le
    linarith [mul_le_mul_of_nonneg_left xh (by positivity : 0 ≤ c*d*β)]
  have d₁ : d ≤ 1/K := min_le_left _ _
  have d₂ : d ≤ lam^2/(256*K) := min_le_right _ _
  change address + h*β ≤ _
  cases tag with
  | empty e a =>
    exact pay 1 le_rfl (by rw [mul_one]; exact d₁.trans ((div_le_iff₀ k).mpr (by nlinarith)))
      (by simpa using a)
  | nontrivial G e u a =>
    exact pay 1 le_rfl (by rw [mul_one]; exact d₁.trans ((div_le_iff₀ k).mpr (by linarith)))
      (by simpa using a)
  | first x y t w f z =>
    exact pay 1 le_rfl (by rw [mul_one]; exact d₂.trans (rotation_cost k l rp t w f))
      (by simpa using z)
  | second t v z y f w =>
    have u : 1 ≤ 1+log t := le_add_of_nonneg_right (log_nonneg z)
    exact pay _ u ((mul_le_mul_of_nonneg_right d₂ (zero_le_one.trans u)).trans
      (mean_cost k l z y f)) w
  | last x y f w z =>
    have l := log_payment k.le (by linarith : 1 ≤ β) bp br
    linarith [wall_cost rb y f,mul_le_mul_of_nonneg_right o βp.le,
      show 0 ≤ c/4*β*E by positivity]
  | success q z =>
    linarith [(div_le_iff₀ r).mp be,mul_le_mul_of_nonneg_right b βp.le,
      show 0 ≤ c/4*β*E by positivity]

end SunHu.Defect
