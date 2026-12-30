import Orient.Rec.Fibre.Clear

noncomputable section
open LJ Real Filter
open scoped Classical
namespace Orient.Rec
open Concrete

private lemma old_star_err {ℓ l q τ : ℝ} (d : Fibre.Frozen ℓ l q τ) (hq : q ≤ 3*τ/8)
    {v : Plane} (hv : err ℓ v ≤ q) : err l v ≤ τ/2 := by
  have shift := d.drift
  rw [div_sub_one d.pos.ne', abs_div, abs_of_pos d.pos, div_le_iff₀ d.pos] at shift
  have gap : |l^2-ℓ^2| ≤ τ/100*ℓ*(3*ℓ) := by
    rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos d.positive d.pos), mul_comm (l+ℓ)]
    exact mul_le_mul shift (by linarith only [d.bounds.2, d.pos]) (add_pos d.positive d.pos).le
      ((abs_nonneg _).trans shift)
  unfold err
  rw [← div_self (pow_pos d.positive 2).ne', ← sub_div, abs_div, abs_of_pos (pow_pos d.positive 2),
    div_le_iff₀ (pow_pos d.positive 2)]
  refine (abs_sub_le _ (ℓ^2) _).trans ?_
  rw [abs_sub_comm (ℓ^2)]
  linarith only [Fibre.err_sq d.pos hv, gap, mul_le_mul_of_nonneg_right hq (sq_nonneg ℓ),
    mul_le_mul_of_nonneg_left d.sq_bound.1 d.tau.le, mul_nonneg d.tau.le (sq_nonneg ℓ)]

theorem old_star {r : Run} {j i : ℕ} {x : Plane} {S : Set Plane} {f : Fin 6 → Plane}
    (ht : 0 < r.a.τ) (hs : r.a.τ ≤ 1/1000) (hc : r.a.c ≤ 1/100)
    (hl : 0 < r.spacing j) (sp : r.Spaced j) (hij : i < j)
    (good : Good (r.spacing j) (r.a.tol j) S x)
    (all : ∀ y ∈ S, near (r.spacing j) x y → Good (r.spacing j) (r.a.tol j) S y)
    (cyc : Fibre.Cyclic (r.spacing j) (r.a.tol j) S x f) :
    Concrete.star S (r.spacing i) (r.a.τ/2) r.a.τ 1.3 x f = 1 := by
  obtain ⟨lo, hi⟩ := Fibre.tol_bounds ht j
  have sharp : r.a.tol j ≤ 3*r.a.τ/8 := by
    unfold Params.tol
    linarith only [show 0 ≤ r.a.τ*(1/(j+1:ℝ)) by positivity]
  have d : Fibre.Frozen (r.spacing j) (r.spacing i) (r.a.tol j) r.a.τ := by
    refine ⟨hl, ht, hs, lo, hi, (sp.2 i hij).1.trans ?_⟩
    have inc : 0 ≤ r.a.tol (i+1) - r.a.tol i := by
      simp only [Params.tol, Nat.cast_add, Nat.cast_one]
      have inv : 1/(i+1+1:ℝ) ≤ 1/(i+1:ℝ) :=
        one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right zero_le_one)
      linarith only [mul_le_mul_of_nonneg_left inv ht.le]
    refine (mul_le_mul_of_nonneg_right hc inc).trans ?_
    linarith only [(Fibre.tol_bounds ht i).1, (Fibre.tol_bounds ht (i+1)).2, ht]
  unfold Concrete.star
  refine Eq.trans (congrArg₂ (· * ·) (x' := (1:ℝ)) (y' := (1:ℝ)) ?_ ?_) (one_mul 1)
  · refine Finset.prod_eq_one fun k _ => ?_
    obtain ⟨a, b, c⟩ := cyc.2 k
    have area := d.area a (cyc.2 (k+1)).1 (by rw [sub_sub_sub_cancel_right]; exact b) c
    rw [Fibre.fall_one (half_lt_self ht) (old_star_err d sharp a),
      Fibre.fall_one (half_lt_self ht) (old_star_err d sharp b),
      Fibre.rise_one (by norm_num) area, one_mul, one_mul]
  refine Eq.trans (tprod_congr (g := fun _ : S => (1:ℝ)) ?_) (by simp)
  intro y
  split
  · rfl
  next hn =>
    apply Fibre.rise_one (by norm_num)
    rw [le_div_iff₀ d.positive]
    by_contra! close
    have near := Fibre.clearance hl lo (by linarith only [hi, hs]) good all y.property
      (not_or.mp hn).1 (by linarith only [close, d.bounds.2, hl])
    exact (not_or.mp hn).2 (cyc.1 _ y.property near)

end Orient.Rec
