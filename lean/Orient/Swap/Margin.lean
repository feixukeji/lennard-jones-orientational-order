import Orient.Swap.Convolution
import Orient.Design.Closure

/-! Numerical constants in (6.1), fixed independently of the period,
stage, temperature, spacing and current correction. -/
noncomputable section
open LJ LJ.Local Filter Set Orient.Concrete
namespace Orient.Swap

def capCount (η K : ℝ) := (1+12*K/η)^2

def chargeConst (w : Window) (η K : ℝ) :=
  let N := capCount η K
  N * (5/2*(pairConst w η * (32/η^2)) + 4*(32/η^2) + 1) +
  2 * (1/2*(N*(N*pairLip w η)) + N*(2*(6*K+η/8)))

variable {a : Params} {j : ℕ}

lemma K_large (a : Params) : 1 ≤ K₀ a := by
  unfold K₀
  linarith [Gen.spacing_pos (by linarith [a.w.hn] : 2 < a.w.n) a.w.hm]

lemma local_count {X : Cloud} {η K R : ℝ} (hη : 0 < η) (hk : 1 ≤ K) (hR : 1 ≤ R)
    (hs : separated none η X) {z : Plane} (h : ∀ x ∈ X, ‖x.1-z‖ ≤ 6*K*R) :
    (X.card:ℝ) ≤ capCount η K * R^2 := by
  have k := zero_lt_one.trans_le hk
  have r := zero_lt_one.trans_le hR
  refine (card_le_disc hη (by positivity : 0 ≤ 6*K*R) X Prod.fst
    (fun x hx y hy ne => (hs x hx y hy ne).le) z h).trans ?_
  rw [capCount,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul,one_mul]
  exact add_le_add hR (le_of_eq (by ring))

set_option maxHeartbeats 600000 in
lemma local_price {R b N M K : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hβ : 1 ≤ a.β) (hη : 0 < a.η) (hr : 1 ≤ R) (hR : a.η ≤ R)
    (hK : 1 ≤ K) (hN : N ∈ Icc 0 (capCount a.η K*R^2)) (hM : M ∈ Icc 0 (capCount a.η K*R^2)) :
    N * errorPerSite a b R + 2 * price a b M (6*K*R) (1/R^6) ≤
      chargeConst a.w a.η K * a.β / R^2 := by
  let D := capCount a.η K
  have r := zero_lt_one.trans_le hr
  have k := zero_lt_one.trans_le hK
  have β := zero_lt_one.trans_le hβ
  have d : 0 ≤ D := sq_nonneg _
  have p := pairConst_pos a.w hη
  have l := pairLip_pos a.w hη
  have h₀ := hb.1
  have h₁ := hM.1
  have h₂ := hN.1
  have gap : 0 < R-a.η/2 := by linarith
  have hb' := hb.2.trans hβ
  have tail : 2/(a.η^2*(R-a.η/2)^4) ≤ 32/a.η^2/R^4 := by
    calc
      _ ≤ 2/(a.η^2*(R/2)^4) := by gcongr; linarith
      _ = _ := by field_simp; ring
  have cost : N * errorPerSite a b R ≤ D*R^2 *
      (a.β*(5/2*(pairConst a.w a.η*(32/a.η^2/R^4))) +
        (4*a.β*(32/a.η^2/R^4) + a.β/R^4)) := by
    unfold errorPerSite pairTail
    have hn : N ≤ D*R^2 := hN.2
    gcongr
  have ht : (1/R^6*(6*K*R) + a.η*(1/R^6)/8) ≤ (1/R^6)*((6*K+a.η/8)*R^2) := by
    rw [show 1/R^6*(6*K*R)+a.η*(1/R^6)/8 = 1/R^6*(6*K*R+a.η/8) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
      (le_mul_of_one_le_right (by positivity) (by nlinarith))
  have conv : price a b M (6*K*R) (1/R^6) ≤
      a.β/2 * (D*R^2 * (D*R^2 * (pairLip a.w a.η * (1/R^6)))) +
      D*R^2 * (2 * ((1/R^6)*((6*K+a.η/8)*R^2) * a.β)) := by
    rw [price,neg_div,abs_neg,abs_of_pos (by positivity : 0 < a.β/2)]
    have hm : M ≤ D*R^2 := hM.2
    gcongr
  refine (add_le_add cost (mul_le_mul_of_nonneg_left conv (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  unfold D chargeConst
  field_simp
  ring

def LocalScale (a : Params) :=
  1 ≤ a.β ∧ a.η ≤ 1 ∧ a.Linit ≤ a.β ∧ 48*K₀ a ≤ a.Lstar ∧
    chargeConst a.w a.η (K₀ a) ≤ a.C

lemma local_scale (w : Window) : ∀ᶠ a in table w, LocalScale a := by
  apply table_iff.mpr
  refine .of_forall fun q => ?_
  filter_upwards [(ge_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with η hη
  intro L _ Ct _ ct _
  let K := 30 * (1+Gen.spacing w.m w.n)
  filter_upwards [knobs_large (by decide : 11 < 26) (48*K),
    knobs_large (by decide : 23 < 26) (chargeConst w η K)] with h hl hc
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (1:ℝ)] with β hb he
  exact fun _ _ => ⟨he,hη,hb,hl.le,hc.le⟩

lemma period_bounds (n : Numeric a) (e : LocalScale a) {p : Period} (hp : a.radius j ≤ p.L) :
    1 ≤ (a.R j:ℝ) ∧ a.η ≤ a.R j ∧ a.η ≤ p.L ∧ 48*K₀ a*a.R j ≤ p.L ∧ a.minL j ≤ p.L := by
  have base : 0 < a.B := by have := n.base; omega
  have k := K_large a
  have b := e.1
  have ko := e.2.2.2.1
  have l : 0 < a.Lstar := by linarith
  have hr : a.β ≤ (a.R j:ℝ) := by
    have g : ⌈a.β^2⌉₊ ≤ a.R j := Nat.le_mul_of_pos_right _ (pow_pos base j)
    exact (show a.β ≤ a.β^2 by nlinarith).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr g))
  have u := b.trans hr
  have f : 48*K₀ a*a.R j ≤ p.L := (mul_le_mul_of_nonneg_right ko (by positivity)).trans hp
  have t : (a.R j:ℝ) ≤ p.L := (le_mul_of_one_le_left (by positivity) (by linarith)).trans f
  refine ⟨u,e.2.1.trans u,(e.2.1.trans u).trans t,f,?_⟩
  cases j with
  | zero => exact e.2.2.1.trans (hr.trans t)
  | succ i =>
    have h : a.R i ≤ a.R (i+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right base (by omega))
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) l.le).trans hp

end Orient.Swap
