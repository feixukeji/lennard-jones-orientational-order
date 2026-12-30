import SunHu.Scales

/-! End of §7. The index i starts at zero and refers to strip l=i+2.
A nonzero terminal error is retained in the weighted cancellation. -/
open Filter Real Finset
noncomputable section
namespace SunHu.Strips

def w (i : ℕ) := (1/2:ℝ)^i
def price (i : ℕ) := ((i:ℝ)+3)^7 * w i
def total := ∑' i, price i

theorem price_sum : Summable price := by
  have a := (summable_nat_add_iff 3).mpr
    (summable_pow_mul_geometric_of_norm_lt_one 7 (r:=(1/2:ℝ)) (by norm_num))
  apply (a.mul_left 8).congr
  intro i
  simp only [price,w,pow_add,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem price_nn (i : ℕ) : 0 ≤ price i := by unfold price w; positivity

theorem cancellation {X M ε c : ℝ} {N : ℕ} {A : ℕ → ℝ}
    (hN : 0 < N) (hm : 0 ≤ M) (hc : 0 ≤ c) (small : ε ≤ c/4)
    (pos : ∀ i, i ≤ N+1 → 0 ≤ A i)
    (h : ∀ i < N, X ≤ M*((i:ℝ)+3)^7 + ε*A (i+2) - c*A i) :
    X ≤ M*total + c*w N*(A N + A (N+1)/2) := by
  let V (i : ℕ) := c*w i*(A i + A (i+1)/2)
  have v (i : ℕ) (e : i ≤ N) : 0 ≤ V i :=
    mul_nonneg (mul_nonneg hc (by unfold w; positivity))
      (add_nonneg (pos i (by omega)) (div_nonneg (pos _ (by omega)) (by norm_num)))
  have step (i) (e : i ∈ range N) :
      X*w i ≤ M*price i + (V (i+1)-V i) := by
    have b := mem_range.mp e
    have f := mul_le_mul_of_nonneg_right small (pos (i+2) (by omega))
    have k := mul_le_mul_of_nonneg_right ((h i b).trans
      (sub_le_sub_right (add_le_add_right f _) _)) (by positivity : 0 ≤ (1/2:ℝ)^i)
    unfold price V w
    rw [pow_succ (1/2:ℝ) i,show i+1+1 = i+2 by rfl]
    linarith only [k]
  have m := sum_le_sum step
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_range_sub] at m
  have mp := mul_le_mul_of_nonneg_left
    (price_sum.sum_le_tsum (range N) (fun i _ => price_nn i)) hm
  change _ ≤ M*total at mp
  change X ≤ M*total + V N
  by_cases a : 0 ≤ X
  · have ow : 1 ≤ ∑ i ∈ range N, w i := by
      simpa [w] using single_le_sum (s:=range N) (f:=w)
        (fun i _ => by unfold w; positivity) (mem_range.mpr hN)
    linarith [v 0 (by omega),le_mul_of_one_le_right a ow]
  · exact (le_of_not_ge a).trans (add_nonneg
      (mul_nonneg hm (tsum_nonneg price_nn)) (v N le_rfl))

/-- The intermediate marginals are allowed nonzero entropy losses.
The signs of both ideal integrals and of the entropy debt are essential. -/
theorem combine {old new ideal periodic E₁ E₂ U V H D c : ℝ}
    (first : old + ideal - log 2 ≤ U + E₁)
    (second : U + ideal - log 2 ≤ V + E₂)
    (output : V ≤ new + periodic + ideal - H)
    (transport : c*D ≤ H + log 2) :
    old - new + ideal - periodic ≤ E₁ + E₂ + 3*log 2 - c*D := by
  linarith

theorem ratio {old new ideal periodic ref gap penalty M ε c : ℝ} {N : ℕ}
    {A : ℕ → ℝ} (hN : 0 < N) (hm : 0 ≤ M) (hc : 0 ≤ c) (small : ε ≤ c/4)
    (pos : ∀ i, i ≤ N+1 → 0 ≤ A i)
    (h : ∀ i < N, old-new+ideal-periodic ≤ M*((i:ℝ)+3)^7 + ε*A (i+2) - c*A i)
    (hu : periodic ≤ ref - gap + penalty) (hl : ref - penalty ≤ ideal) :
    old - new ≤ -gap + 2*penalty + M*total + c*w N*(A N + A (N+1)/2) := by
  linarith [cancellation hN hm hc small pos h]




def length (R : ℝ) : ℕ := 12*⌈log R/log 2⌉₊

theorem length_bound {R : ℝ} (h : 1 < R) :
    2 ≤ length R ∧ R^12 ≤ (2:ℝ)^length R := by
  let n := ⌈log R/log 2⌉₊
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have he : log R/log 2 ≤ (n:ℝ) := Nat.le_ceil _
  have hp : 0 < (n:ℝ) := (div_pos (log_pos h) h₂).trans_le he
  have hn : 0 < n := by exact_mod_cast hp
  have le : R ≤ (2:ℝ)^n := by
    rw [←log_le_log_iff (by linarith) (by positivity),log_pow]
    exact (div_le_iff₀ h₂).mp he
  change 2 ≤ 12*n ∧ R^12 ≤ (2:ℝ)^(12*n)
  rw [Nat.mul_comm 12,pow_mul]
  exact ⟨by omega,pow_le_pow_left₀ (by linarith) le _⟩

theorem end_strip {R β : ℝ} (h : 1 < R) (p : 1 ≤ β) (b : β^2 ≤ R) {N : ℕ}
    (e : N+1 = length R) :
    w N * (β*R^((9:ℝ)/4)) ≤ 2 := by
  have pr : 0 < R := by linarith
  have pq : 0 < β := by linarith
  have u : R^((9:ℝ)/4) ≤ R^3 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le h.le (by norm_num)
  have a := (length_bound h).2
  rw [←e,pow_succ (2:ℝ) N] at a
  unfold w
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
  apply le_trans _ a
  have v : β ≤ R := by nlinarith
  apply (mul_le_mul v u (by positivity) pr.le).trans
  rw [←pow_succ']
  exact pow_le_pow_right₀ h.le (by norm_num)

theorem log_remainder {R β : ℝ} (h : 1 ≤ R) (p : 1 ≤ β) (b : β^2 ≤ R) :
    β*R^(-(7:ℝ)/4)*(1+log R)^8 ≤ 8^8 := by
  have pr : 0 < R := by linarith
  have pq : 0 < β := by linarith
  have l := log_le_sub_one_of_pos (rpow_pos_of_pos pr (1/8))
  rw [log_rpow pr] at l
  have e : (1+log R)^8 ≤ (8*R^((1:ℝ)/8))^8 :=
    pow_le_pow_left₀ (by linarith [log_nonneg h]) (by linarith) _
  rw [mul_pow,←rpow_mul_natCast pr.le] at e
  norm_num at e
  have u : β ≤ R^((3:ℝ)/4) := by
    have a := pow_le_pow_left₀ (by positivity) b 2
    rw [← pow_mul] at a
    apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by norm_num) (by positivity)
    rw [←rpow_mul_natCast pr.le]
    norm_num
    exact a.trans (pow_le_pow_right₀ h (by norm_num))
  apply (mul_le_mul (mul_le_mul_of_nonneg_right u (by positivity)) e (by positivity)
    (by positivity : 0 ≤ R^((3:ℝ)/4) * R^(-(7:ℝ)/4))).trans
  rw [←rpow_add pr, show (3:ℝ)/4 + -7/4 = -1 by norm_num, rpow_neg_one]
  field_simp
  norm_num

end SunHu.Strips

