import Order.AcrossHoles

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {d l T : ℝ} {a : Params}

theorem partner_count (hd : 0 < d) (low : d ≤ l) (ht : 1 ≤ T)
    (he : 0 < a.η) (buf : 2/a.η^2 ≤ a.buffer*l) (hq : a.analytic ≤ 1/100)
    (card : (b.placed p y).card = b.fixed + b.free)
    (sep : separated p a.η (b.placed p y)) (ok : Buffered a p b y l)
    (i : Fin b.free) :
    ((univ.filter fun j : b.Label => sepDist p (b.pos y j) (y i) < 2*T).card:ℝ) ≤
      countFactor d * T^3 := by
  let S := univ.filter fun j : b.Label => sepDist p (b.pos y j) (y i) < 2*T
  have near (j) (hj : j ∈ S) : sepDist p (b.pos y j) (y i) < 2*T := (mem_filter.mp hj).2
  have hl := hd.trans_le low
  have tp := zero_lt_one.trans_le ht
  have apart := Record.apart_of_card card sep
  by_cases small : 2*T ≤ a.buffer*l
  · have good (j) (hj : j ∈ S) :
        Good l a.analytic (lifted b p y) (p.wrap (b.pos y j)) := by
      have mem : b.particle p y j ∈ b.placed p y := by
        rw [Record.placed_eq]
        exact mem_image_of_mem _ (mem_univ _)
      apply ok i _ mem
      change sepDist p (p.wrap (b.pos y j)) (y i) ≤ _
      rw [← p.sep_wrap, p.wrap_eq (p.wrap_spec _).1, p.sep_wrap]
      exact (near j hj).le.trans small
    have gap : Rec.Apart p (l/4) S (b.pos y) := by
      intro j hj k hk ne
      have pos := he.trans (apart j (mem_univ _) k (mem_univ _) ne)
      rw [← p.sep_wrap] at pos ⊢
      refine lt_of_lt_of_le (show l/4 < l/2 by linarith only [hl]) ?_
      by_contra! close
      obtain ⟨v,hv⟩ := p.sep_approx close
      have nz := pos.trans_le (p.sep_le _ _ v)
      rw [sub_add_eq_add_sub] at hv nz
      have mem : p.wrap (b.pos y j) + p.shift v ∈ lifted b p y :=
        (lift_shift _ _ _ _).mpr (good j hj).1
      exact hv.not_ge (Rec.good_gap hl (hq.trans (by norm_num)) (good k hk) mem
        (sub_ne_zero.mp (norm_pos_iff.mp nz)))
    refine (Rec.period_count (by positivity : 0 < l/4) (by positivity : 0 ≤ 2*T) gap near).trans ?_
    calc
      _ ≤ ((32/d+5)*T)^2 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [show (4:ℝ)*(2*T)/(l/4) = 32/l*T by ring, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hd low) tp.le)
          (le_mul_of_one_le_right (by norm_num) ht)
      _ ≤ countFactor d * T^3 := by
        rw [mul_pow, countFactor]
        exact mul_le_mul (le_add_of_nonneg_right (by norm_num))
          (pow_le_pow_right₀ ht (by norm_num)) (sq_nonneg _) (by positivity)
  have inv : a.η⁻¹ ≤ √T := by
    apply Real.le_sqrt_of_sq_le
    rw [inv_pow]
    rw [div_eq_mul_inv] at buf
    linarith only [buf, lt_of_not_ge small]
  have root : 1 ≤ T*√T := one_le_mul_of_one_le_of_one_le ht (Real.one_le_sqrt.mpr ht)
  refine (Rec.period_count he (by positivity : 0 ≤ 2*T) (apart.mono (subset_univ S)) near).trans ?_
  calc
    _ ≤ (13*(T*√T))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_eq_mul_inv]
      linarith only [mul_le_mul_of_nonneg_left inv tp.le, root]
    _ = 169*T^3 := by rw [mul_pow, mul_pow, Real.sq_sqrt tp.le]; ring
    _ ≤ countFactor d * T^3 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

end Orient.Vib.Pinned
