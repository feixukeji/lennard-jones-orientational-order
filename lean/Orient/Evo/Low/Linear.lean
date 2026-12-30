import Orient.Evo.Low.Rows

/-! The first variation at the perfect lattice sums to zero on a period.
This uses periodicity alone, for both the pair terms and the finite lists. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {M : ℕ} [NeZero M] {u : Field M} {a : Params} {l : ℝ}

def delta (u : Field M) (i : Site M) (v : Lattice) := periodic u i v - u i

def rel (a : Params) (l : ℝ) (u : Field M) (i : Site M) : Patch :=
  triPoint l + (Real.sqrt a.β)⁻¹ • delta u i

lemma delta_zero (u : Field M) (i : Site M) : delta u i 0 = 0 := by
  have d : red M 0 = 0 := by apply Prod.ext <;> simp [red]
  rw [delta,periodic_eq,d,add_zero,sub_self]

lemma sum_delta (u : Field M) (v : Lattice) : ∑ i, delta u i v = 0 := by
  simp only [delta,periodic_eq,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (red M v)) u)

lemma linear_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] (q : ι → E) (z : E) (f : E → ℝ)
    (h : DifferentiableAt ℝ f z) (cancel : ∑ i, q i = 0) :
    ∑ i, deriv (fun t : ℝ => f (z + t • q i)) 0 = 0 := by
  have e (i : ι) : deriv (fun t : ℝ => f (z + t • q i)) 0 = fderiv ℝ f z (q i) := by
    have d := ((hasDerivAt_id' (0:ℝ)).smul_const (q i)).const_add z
    rw [one_smul] at d
    have t : HasFDerivAt f (fderiv ℝ f z) (z+(0:ℝ) • q i) := by simpa using h.hasFDerivAt
    exact (t.comp_hasDerivAt 0 d).deriv
  simp only [e,← map_sum,cancel,map_zero]

lemma delta_norm (h : Edges u (810*(a.b*Real.sqrt a.β))) (b : 0 < a.b)
    (i : Site M) (v w : Lattice) :
    ‖delta u i v - delta u i w‖ ≤ 1620*a.b*Real.sqrt a.β*‖Rigid.T (v-w)‖ := by
  have t := h.delta (repIdx i+w) (v-w)
  rw [show repIdx i+w+(v-w) = repIdx i+v by abel,red_add,red_add,red_rep] at t
  rw [delta,delta,sub_sub_sub_cancel_right,periodic_eq,periodic_eq]
  exact t.trans ((mul_le_mul_of_nonneg_right (coords _) (by positivity)).trans_eq (by ring))

lemma shield_flat (h : Edges u (810*(a.b*Real.sqrt a.β))) (b : 0 < a.b)
    (β : 0 < a.β) (hl : 0 < l) (tiny : 1620*a.b ≤ a.pairTol*l)
    (i : Site M) {v w : Lattice} (ne : v ≠ w) :
    cap (a.pairTol * Real.sqrt a.β * ‖triPoint l v-triPoint l w‖)
      ‖delta u i v - delta u i w‖ = 1 := by
  rw [triPoint_sub,norm_scaled hl.le]
  have nh : 0 < ‖Rigid.T (v-w)‖ := zero_lt_one.trans_le (norm_one _ (sub_ne_zero.mpr ne))
  have hp : 0 < a.pairTol := pos_of_mul_pos_left (by linarith : 0 < a.pairTol*l) hl.le
  have hh : 0 < a.pairTol * Real.sqrt a.β * (l*‖Rigid.T (v-w)‖) := by positivity
  refine flat (by linarith) ?_
  refine (delta_norm h b i v w).trans ?_
  linarith [mul_le_mul_of_nonneg_right tiny
    (show 0 ≤ Real.sqrt a.β * ‖Rigid.T (v-w)‖ by positivity)]

lemma shield_one (h : Edges u (810*(a.b*Real.sqrt a.β))) (b : 0 < a.b)
    (β : 0 < a.β) (hl : 0 < l) (tiny : 1620*a.b ≤ a.pairTol*l)
    (i : Site M) (V : Finset Lattice) : shield a V (triPoint l) (delta u i) = 1 := by
  rw [shield,Finset.prod_eq_one (fun v _ => Finset.prod_eq_one fun w hw =>
    shield_flat h b β hl tiny i (Finset.mem_erase.mp hw).1.symm),Real.sqrt_one]

lemma potential_diff (w : Window) {z : Plane} (nz : z ≠ 0) :
    DifferentiableAt ℝ (fun x : Plane => Gen.V w.m w.n ‖x‖) z := by
  have d : DifferentiableAt ℝ (fun x : Plane => ‖x‖) z :=
    differentiableAt_id.norm ℝ nz
  simp only [Gen.V,div_eq_mul_inv]
  exact ((d.rpow_const (p := -w.m) (Or.inl (norm_ne_zero_iff.mpr nz))).const_mul w.n |>.fun_sub
    ((d.rpow_const (p := -w.n) (Or.inl (norm_ne_zero_iff.mpr nz))).const_mul w.m)).mul_const _

def V (a : Params) (x : Plane) := Gen.V a.w.m a.w.n ‖x‖

lemma sum_pair (h : Edges u (810*(a.b*Real.sqrt a.β))) (b : 0 < a.b)
    (β : 0 < a.β) (hl : 0 < l) (tiny : 1620*a.b ≤ a.pairTol*l)
    {v : Lattice} (ne : v ≠ 0) :
    ∑ i, pair a (triPoint l v) (delta u i v) =
      a.β * ∑ i, (V a (rel a l u i v) - V a (triPoint l v)) := by
  let z := triPoint l v
  have nz : z ≠ 0 := by
    apply norm_ne_zero_iff.mp
    unfold z
    rw [norm_scaled hl.le]
    exact (mul_pos hl (zero_lt_one.trans_le (norm_one _ ne))).ne'
  let d := fun i => deriv (fun t : ℝ => V a (z+t • delta u i v)) 0
  have zero : ∑ i, d i = 0 := linear_zero _ z (V a) (potential_diff _ nz) (sum_delta u v)
  let c := (Real.sqrt a.β)⁻¹
  have e (i) : pair a z (delta u i v) =
      a.β * (V a (rel a l u i v) - V a z - c * d i) := by
    have q := shield_flat h b β hl tiny i ne
    rw [delta_zero,sub_zero,triPoint_sub,sub_zero] at q
    unfold pair
    dsimp only
    rw [show cap (a.pairTol * Real.sqrt a.β * ‖z‖) ‖delta u i v‖ = 1 from q,one_mul,
      add_sub_cancel,zero_smul,add_zero]
    rfl
  change ∑ i, pair a z _ = _
  simp only [e,← Finset.mul_sum,Finset.sum_sub_distrib,zero,mul_zero,sub_zero]
  rfl

end Orient.Evo.Low
