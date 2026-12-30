import Order.Cyclic
import Orient.PerLim.Stars

open LJ LJ.Local
namespace Orient

namespace ChangeSpacing

variable {l t : ℝ} {v : Plane}

private lemma err_iff (hl : 0 < l) :
    err l v ≤ t ↔ |‖v‖ ^ 2 - l ^ 2| ≤ t * l ^ 2 := by
  rw [err, ← div_self (sq_pos_of_pos hl).ne', ← sub_div, abs_div,
    abs_of_pos (sq_pos_of_pos hl), div_le_iff₀ (sq_pos_of_pos hl)]

private lemma radius (hl : 0 < l) (ht : t ≤ 1/1000) (hv : err l v ≤ t) :
    0.99*l ≤ ‖v‖ ∧ ‖v‖ ≤ 1.01*l := by
  have h := abs_le.mp ((err_iff hl).mp (hv.trans ht))
  constructor
  · exact le_of_sq_le_sq (by linarith [sq_nonneg l]) (norm_nonneg _)
  · exact le_of_sq_le_sq (by linarith [sq_nonneg l]) (by positivity)

private lemma separation {X : Set Plane} {x y : Plane} (hl : 0 < l) (ht : t ≤ 1/1000)
    (hx : Good l t X x) (hy : y ∈ X) (hne : y ≠ x) : 0.99*l ≤ ‖y-x‖ := by
  rcases le_total ‖y-x‖ (13/10*l) with h | h
  · obtain ⟨_, w, _, _, cover, test⟩ := hx
    obtain ⟨i, rfl⟩ := cover y hy ⟨hne, h⟩
    exact (radius hl ht (test i).1).1
  · linarith

/- For the projections a, b, b-a onto the first three axes, one squared
projection is at least half their sum. -/
private lemma three_axes {a b h : ℝ} (i : a^2 < h) (j : b^2 < h)
    (k : (b-a)^2 < h) : a^2 + b^2 + (b-a)^2 < 2*h := by
  rcases le_or_gt (a*b) 0 with e | e
  · linarith
  rcases le_or_gt (a^2) (a*b) with u | u
  · linarith
  have v : b^2 ≤ a*b := by
    by_contra! t
    linarith [mul_lt_mul_of_pos_right u e, mul_lt_mul_of_pos_left t (e.trans u)]
  linarith

private lemma projection (u d : Plane) :
    ∃ k : ℕ, k < 6 ∧ 0.86*‖u‖*‖d‖ ≤ inner ℝ d (rp k u) := by
  by_contra! h
  have bound (i : ℕ) (hi : i < 3) :
      (inner ℝ d (rp i u))^2 < (0.86*‖u‖*‖d‖)^2 := by
    have opp := h (i+3) (by omega)
    rw [rp_add_three, inner_neg_right] at opp
    rw [← sq_abs]
    exact pow_lt_pow_left₀ (abs_lt.mpr ⟨by linarith, h i (by omega)⟩)
      (abs_nonneg _) (by decide)
  have a := bound 0 (by decide)
  have b := bound 1 (by decide)
  have c := bound 2 (by decide)
  change (inner ℝ d u)^2 < _ at a
  change (inner ℝ d (rot6 u))^2 < _ at b
  change (inner ℝ d (rot6 (rot6 u)))^2 < _ at c
  rw [rot6_rot6, inner_sub_right] at c
  have s := three_axes a b c
  rw [inner_rot6, real_inner_comm u d] at s
  have e : (Real.sqrt 3 * Local.cross u d)^2 =
      3*(‖u‖^2*‖d‖^2 - (inner ℝ u d)^2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), cross_sq]
  linarith [sq_nonneg (‖u‖*‖d‖)]

/- Every point in the outer annulus is close to one of the six actual
neighbours. Compare first to an exact rotation, then sum the step errors. -/
private lemma guard (hl : 0 < l) (ht : t ≤ 1/1000) (w : Fin 6 → Plane)
    (test : ∀ i, err l (w i) ≤ t ∧ err l (w (i+1) - w i) ≤ t ∧
      0 < Local.cross (w i) (w (i+1)))
    (d : Plane) (lo : 1.3*l ≤ ‖d‖) (hi : ‖d‖ ≤ 1.36*l) :
    ∃ i, ‖d - w i‖ ≤ 0.91*l := by
  obtain ⟨k, hk, p⟩ := projection (w 0) d
  obtain ⟨a, b⟩ := radius hl ht (test 0).1
  have ideal : ‖d - rp k (w 0)‖ ≤ 0.9*l := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_sub_sq_real, norm_rp]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hi 2, pow_le_pow_left₀ (norm_nonneg _) b 2,
      mul_le_mul a lo (by positivity) (norm_nonneg _), sq_nonneg l]
  have step (i : Fin 6) : ‖w (i+1) - rot6 (w i)‖ ≤ 0.002*l := by
    have ht₀ : 0 ≤ t := (abs_nonneg _).trans (test i).1
    have s := hex_step hl ht₀ (by linarith) ((err_iff hl).mp (test i).1)
      ((err_iff hl).mp (test (i+1)).1) ((err_iff hl).mp (test i).2.1) (test i).2.2
    linarith [mul_le_mul_of_nonneg_right ht hl.le]
  have close (n : ℕ) (hn : n < 6) : ‖w ⟨n, hn⟩ - rp n (w 0)‖ ≤ n*(0.002*l) := by
    induction n with
    | zero => change ‖w 0 - w 0‖ ≤ _; simp
    | succ n ih =>
      have hn' : n < 6 := by omega
      have next : (⟨n+1, hn⟩ : Fin 6) = ⟨n, hn'⟩ + 1 :=
        Fin.ext (Nat.mod_eq_of_lt hn).symm
      rw [rp, Nat.cast_succ, next]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (rot6 (w ⟨n, hn'⟩)) _).trans
      rw [← map_sub, rot6.norm_map]
      linarith [ih hn', step ⟨n, hn'⟩]
  refine ⟨⟨k, hk⟩, (norm_sub_le_norm_sub_add_norm_sub _ (rp k (w 0)) _).trans ?_⟩
  rw [norm_sub_rev (rp k (w 0))]
  have hk' : (k : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hk
  linarith [close k hk, mul_le_mul_of_nonneg_right hk' hl.le]

private lemma clearance {X : Set Plane} {x y : Plane} (hl : 0 < l) (ht : t ≤ 1/1000)
    (clean : ∀ z ∈ X, Good l t X z) (hx : x ∈ X) (hy : y ∈ X)
    (hne : y ≠ x) (hi : ‖y-x‖ ≤ 1.36*l) : near l x y := by
  refine ⟨hne, ?_⟩
  by_contra! lo
  obtain ⟨_, w, _, mem, _, test⟩ := clean x hx
  obtain ⟨i, h⟩ := guard hl ht (fun i => w i - x) (fun i => ⟨(test i).1,
    by rw [sub_sub_sub_cancel_right]; exact (test i).2.1, (test i).2.2⟩)
    (y-x) (by linarith) hi
  rw [sub_sub_sub_cancel_right] at h
  have ne : y ≠ w i := by
    rintro rfl
    exact lo.not_ge (mem i).2.2
  linarith [separation hl ht (clean _ (mem i).1) hy ne]

end ChangeSpacing

open ChangeSpacing in
theorem change_spacing {ℓ l q t : ℝ} (S : Config)
    (hl : 0 < ℓ) (hq : 0 < q) (hs : q ≤ 1/1000) (ht : t ≤ q/10)
    (drift : |l-ℓ| ≤ q/10*ℓ) (clean : ∀ x ∈ S.val, Good l t S.val x) :
    ∀ x ∈ S.val, Good ℓ q S.val x := by
  have bounds := abs_le.mp drift
  have small := mul_le_mul_of_nonneg_right hs hl.le
  have lp : 0 < l := by linarith
  have ts : t ≤ 1/1000 := by linarith
  have upper : l^2 ≤ 1.1*ℓ^2 := by
    linarith [pow_le_pow_left₀ lp.le (show l ≤ 1.01*ℓ by linarith) 2, sq_nonneg ℓ]
  have delta : |l^2-ℓ^2| ≤ q/10*ℓ*(3*ℓ) := by
    rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos lp hl), mul_comm (l+ℓ)]
    exact mul_le_mul drift (by linarith) (add_pos lp hl).le (by positivity)
  have bond {v : Plane} (hv : err l v ≤ t) : err ℓ v ≤ q := by
    rw [err_iff hl]
    refine (abs_sub_le _ (l^2) _).trans ?_
    linarith [(err_iff lp).mp (hv.trans ht), mul_le_mul_of_nonneg_left upper hq.le,
      mul_nonneg hq.le (sq_nonneg ℓ)]
  intro x hx
  obtain ⟨_, w, inj, mem, cover, test⟩ := clean x hx
  refine ⟨hx, w, inj, fun i => ⟨(mem i).1, (mem i).2.1, ?_⟩, ?_,
    fun i => ⟨bond (test i).1, bond (test i).2.1, (test i).2.2⟩⟩
  · linarith [(radius lp ts (test i).1).2]
  · intro y hy hn
    exact cover y hy (clearance lp ts clean hx hy hn.1 (by linarith [hn.2]))

end Orient
