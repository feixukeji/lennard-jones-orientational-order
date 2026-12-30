import SunHu.Gain

/-! From the two exchange inequalities to the selected integral ratio
(7.1), with constants uniform in the stage and the channel. -/
open Real Filter
noncomputable section
namespace SunHu.Channel

def loss (β R lam : ℝ) :=
  1 + β*lam^2 + β*R^(-(7:ℝ)/4)*(1+log R)^8

/-- The ideal, periodic and intermediate values here are logarithms
or free entropies. Zo and Zn are masses. The intermediate joint law
is not replaced by a product of its marginals. -/
def Exchanges (β R lam K c gap Zo Zn : ℝ) :=
  0 ≤ Zo ∧ 0 ≤ Zn ∧ (0 < Zo → 0 < Zn ∧
    ∃ (N : ℕ) (A : ℕ → ℝ) (ε ref ideal periodic : ℝ),
      N+1 = Strips.length R ∧ ε ≤ c/4 ∧
      (∀ i ≤ N+1, 0 ≤ A i ∧ A i ≤ K*(β*R^((9:ℝ)/4))) ∧
      ref-K*(1+log R) ≤ ideal ∧ periodic ≤ ref-gap+K*(1+log R) ∧
      ∀ i < N, ∃ U V H E₁ E₂ : ℝ,
        log Zo + ideal - log 2 ≤ U+E₁ ∧
        U+ideal-log 2 ≤ V+E₂ ∧
        V ≤ log Zn+periodic+ideal-H ∧
        c*A i ≤ H+log 2 ∧
        E₁+E₂+3*log 2 ≤ K*loss β R lam*((i:ℝ)+3)^7 + ε*A (i+2))

theorem tail_term {R β K c : ℝ} (hr : 1 < R) (p : 1 ≤ β) (b : β^2 ≤ R)
    (hk : 0 ≤ K) (hc : 0 ≤ c) {N : ℕ} (e : N+1 = Strips.length R)
    {A : ℕ → ℝ} (pos : ∀ i ≤ N+1, 0 ≤ A i ∧ A i ≤ K*(β*R^((9:ℝ)/4))) :
    c*Strips.w N*(A N + A (N+1)/2) ≤ 3*c*K := by
  have f := Strips.end_strip hr p b e
  have g := (pos N (Nat.le_succ N)).2
  have h := (pos (N+1) le_rfl).2
  have a : 0 ≤ c*Strips.w N := mul_nonneg hc (by unfold Strips.w; positivity)
  have d := mul_le_mul_of_nonneg_left f (mul_nonneg hc hk)
  linarith [mul_le_mul_of_nonneg_left g a,mul_le_mul_of_nonneg_left h a]

theorem select {B K c c₀ c₂ lam : ℝ} (hb : 1 ≤ B) (hk : 0 ≤ K) (hc : 0 ≤ c)
    (gain : 0 < c₂) (small : K*Strips.total*lam^2 ≤ c₀/2) :
    ∀ᶠ β : ℝ in atTop, ∀ j : ℕ, ∀ Zo Zn : ℝ,
      Exchanges β (Scale.R β B j) lam K c (Gain.saving c₀ c₂ β j) Zo Zn →
      Zo ≤ exp (-Gain.saving (c₀/2) (c₂/2) β j)*Zn := by
  let a := 2*K + K*(1+8^8)*Strips.total + 3*c*K
  filter_upwards [Gain.channel_gain (c₀:=c₀) hb gain
    (show 0 ≤ 2*K by positivity) a,eventually_gt_atTop 1] with β t h j Zo Zn r
  have bp : 0 < β := by linarith
  have b := Scale.lower hb β j
  let R := Scale.R β B j
  have hr : 1 < R := by unfold R; nlinarith
  have rp := zero_lt_one.trans hr
  obtain ⟨o,u,k⟩ := r
  rcases o.eq_or_lt with e|ho
  · rw [←e]; positivity
  obtain ⟨hn,N,A,ε,ref,ideal,periodic,e,e',p,lo,up,step⟩ := k ho
  apply Gain.ratio_of_log ho.le hn
  intro _
  have hn' : 0 < N := by
    have q := (Strips.length_bound hr).1
    unfold R at q
    omega
  have term (i : ℕ) (hi : i < N) : log Zo-log Zn+ideal-periodic ≤
      K*loss β R lam*((i:ℝ)+3)^7 + ε*A (i+2) - c*A i := by
    obtain ⟨_,_,_,_,_,x,y,z,d,s⟩ := step i hi
    exact (Strips.combine x y z d).trans (sub_le_sub_right s _)
  have lm : 0 ≤ K*loss β R lam := by unfold loss; positivity
  have res := Strips.ratio hn' lm hc e' (fun i l => (p i l).1) term up lo
  have endpt := tail_term hr h.le b hk hc e p
  have logle : log R ≤ log (Scale.size β B j) := log_le_log rp (by
    unfold Scale.size R; linarith)
  have l := Strips.log_remainder hr.le h.le b
  have nn : 0 ≤ Strips.total := tsum_nonneg Strips.price_nn
  apply t j _ (β*K*Strips.total*lam^2)
  · unfold loss at res
    unfold a R at *
    linarith [mul_le_mul_of_nonneg_left logle hk,
      mul_le_mul_of_nonneg_left l (mul_nonneg hk nn)]
  · linarith [mul_le_mul_of_nonneg_left small bp.le]

end SunHu.Channel

