import Orient.Design.Calibration

/-! §7.5. The boundary term in the weighted sum involves exactly the last
two levels. The weight at the first level is normalized to one. -/
noncomputable section
open Filter Set Orient.Concrete
namespace Orient.Swap

def moment := ∑' n : ℕ, ((n:ℝ)+3)^7 * (1/2:ℝ)^n

lemma moment_nonneg : 0 ≤ moment := tsum_nonneg fun n => by positivity

lemma moment_bound (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n:ℝ)+3)^7 * (1/2:ℝ)^n ≤ moment := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 7 (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have s : Summable (fun n : ℕ => ((n:ℝ)+3)^7 * (1/2:ℝ)^n) := by
    convert (h.comp_injective (i := fun n : ℕ => n+3) (fun _ _ e => Nat.add_right_cancel e)).mul_left 8 using 1
    ext n
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_ofNat,pow_add]
    ring
  exact s.sum_le_tsum _ fun _ _ => by positivity

lemma weighted {N : ℕ} (hn : 0 < N) {A : ℕ → ℝ} {X E c : ℝ}
    (he : 0 ≤ E) (hc : 0 ≤ c) (ha : ∀ n ≤ N+1, 0 ≤ A n)
    (h : ∀ n < N, X ≤ E*((n:ℝ)+3)^7 + c/4*A (n+2) - c*A n) :
    X ≤ E * moment + (1/2:ℝ)^N * c * (A N + A (N+1)/2) := by
  let w := fun n : ℕ => (1/2:ℝ)^n
  let t := fun n => w n * c * (A n + A (n+1)/2)
  have pos (n) (e : n ≤ N) : 0 ≤ t n := by
    have := ha n (by omega)
    have := ha (n+1) (by omega)
    unfold t w
    positivity
  change X ≤ _ + t N
  by_cases hx : X ≤ 0
  · exact hx.trans (add_nonneg (mul_nonneg he moment_nonneg) (pos N le_rfl))
  have hx' := le_of_not_ge hx
  have left : X ≤ ∑ i ∈ Finset.range N, w i * X := by
    simpa only [w,pow_zero,one_mul] using Finset.single_le_sum
      (f := fun i => w i * X) (fun i _ => mul_nonneg (by unfold w; positivity) hx')
      (Finset.mem_range.mpr hn)
  have calc₁ : ∀ i ∈ Finset.range N,
      w i * X ≤ E * (((i:ℝ)+3)^7 * w i) + (t (i+1) - t i) := by
    intro i hi
    refine (mul_le_mul_of_nonneg_left (h i (Finset.mem_range.mp hi)) (by unfold w; positivity :
      0 ≤ w i)).trans_eq ?_
    simp only [t,w,pow_succ,Nat.add_assoc]
    ring
  have summed := left.trans (Finset.sum_le_sum calc₁)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub] at summed
  exact summed.trans (add_le_add (mul_le_mul_of_nonneg_left (moment_bound N) he)
    (sub_le_self _ (pos _ (Nat.zero_le N))))

def last (a : Params) (j : ℕ) := 12 * Nat.clog 2 (a.R j)

lemma last_bound {a : Params} (n : Numeric a) (j : ℕ) :
    2 ≤ last a j ∧ a.β * (a.R j:ℝ)^3 ≤ (2:ℝ)^last a j := by
  have hb : 2 ≤ a.β := by linarith [n.cold,n.big]
  have hr : a.β ≤ (a.R j:ℝ) := by
    have b : 1 ≤ a.B^j := one_le_pow₀ (by have := n.base; omega)
    have e : ⌈a.β^2⌉₊ ≤ a.R j := Nat.le_mul_of_pos_right _ b
    exact (show a.β ≤ a.β^2 by nlinarith).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr e))
  have cl := Nat.le_pow_clog (by decide : 1 < 2) (a.R j)
  have hR : 2 ≤ a.R j := by exact_mod_cast hb.trans hr
  constructor
  · have : Nat.clog 2 (a.R j) ≠ 0 := by
      intro e
      rw [e,pow_zero] at cl
      omega
    unfold last
    omega
  unfold last
  rw [mul_comm 12,pow_mul]
  calc
    _ ≤ (a.R j:ℝ) * (a.R j:ℝ)^3 := by gcongr
    _ = (a.R j:ℝ)^4 := by ring
    _ ≤ (a.R j:ℝ)^12 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast cl) _

def expense (a : Params) := a.C + a.rateCost*a.β*a.lam^2

lemma absorb {a : Params} {j : ℕ} (num : Numeric a) (cold : a.Cold)
    (he : 0 ≤ expense a) {A : ℕ → ℝ} {X c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (ha : ∀ n ≤ last a j, A n ∈ Icc 0 (a.C*a.β*(a.R j:ℝ)^3))
    (h : ∀ n, n+2 ≤ last a j →
      X ≤ expense a*((n:ℝ)+3)^7 + c/4*A (n+2) - c*A n) :
    X ≤ expense a * moment + 3*a.C := by
  obtain ⟨hl,hr⟩ := last_bound num j
  let N := last a j-1
  have e : N+1 = last a j := by unfold N; omega
  refine (weighted (N := N) (by omega) he hc.1 (A := A)
    (fun n hn => (ha n (by omega)).1) fun n hn => h n (by omega)).trans ?_
  apply add_le_add le_rfl
  have pos := cold.2.1
  have b (k : ℕ) (hk : k ≤ last a j) : A k ≤ a.C*2^(N+1) := by
    rw [e]
    exact (ha k hk).2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr pos.le)
  have h₁ := b N (by omega)
  have h₂ := b (N+1) (by omega)
  have hn := (ha N (by omega)).1
  have hn' := (ha (N+1) (by omega)).1
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hc.2)
    (by positivity)).trans ?_
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
  rw [pow_succ] at h₁ h₂
  linarith

def Budget (a : Params) :=
  0 ≤ expense a ∧ expense a*moment+3*a.C ≤ (a.c₀-a.c₃)*a.β ∧
    a.c₄ ≤ a.c₂/2

lemma budget (w : Window) : ∀ᶠ a in table w, Budget a := by
  apply table_iff.mpr
  refine .of_forall fun q => .of_forall fun η L _ Ct _ ct _ => ?_
  have g₃ := after (by decide : 17 < 26) (fun h => 2*h 16)
    (by intro h j hj x; simp [Function.update_of_ne (by omega : 16 ≠ j)])
  have g₄ := after (by decide : 21 < 26) (fun h => 2*h 20)
    (by intro h j hj x; simp [Function.update_of_ne (by omega : 20 ≠ j)])
  have small := after (by decide : 18 < 26) (fun h => 4*h 15*moment*h 16)
    (by intro h j hj x; simp [Function.update_of_ne (by omega : 16 ≠ j),
      Function.update_of_ne (by omega : 15 ≠ j)])
  filter_upwards [g₃,g₄,small,knobs_large (by decide : 15 < 26) 0,
    knobs_large (by decide : 16 < 26) 0,knobs_large (by decide : 18 < 26) 1,
    knobs_large (by decide : 20 < 26) 0,knobs_large (by decide : 23 < 26) 1]
    with h h₃ h₄ hs hr h₀ hl h₂ hC
  have cp : 0 < h 23 := by linarith
  have lu : 0 < h 18 := by linarith
  have c₃ : 0 < h 17 := by linarith
  have c₄ : 0 < h 21 := by linarith
  have dc : (h 17)⁻¹ ≤ (h 16)⁻¹/2 := by field_simp; linarith
  have dl : h 15 * ((h 18)⁻¹)^2 * moment ≤ (h 16)⁻¹/4 := by
    field_simp
    nlinarith
  filter_upwards [eventually_ge_atTop (4*(h 23*moment+3*h 23)*h 16),
    eventually_ge_atTop (0:ℝ)] with β ht hb
  intro t _
  refine ⟨show 0 ≤ h 23 + h 15 * β * ((h 18)⁻¹)^2 by positivity,?_,?_⟩
  · have l : h 23*moment+3*h 23 ≤ (h 16)⁻¹/4*β := by field_simp; linarith
    change (h 23+h 15*β*((h 18)⁻¹)^2)*moment+3*h 23 ≤ ((h 16)⁻¹-(h 17)⁻¹)*β
    linarith [mul_le_mul_of_nonneg_right dc hb,mul_le_mul_of_nonneg_right dl hb]
  change (h 21)⁻¹ ≤ (h 20)⁻¹/2
  field_simp
  linarith

end Orient.Swap
