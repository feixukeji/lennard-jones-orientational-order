import SunHu.Jump

/-! §8.3, maximum principle for the leading far group with a source.
The state space need not be compact. The proof uses a scalar integrating
factor for each state and takes a supremum only at the end. -/
open Real MeasureTheory Set
noncomputable section
namespace SunHu.Jump
variable {X : Type*} [MeasurableSpace X]

def jump (b : ℝ → X → Measure X) (u : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  ∫ y, u t y - u t x ∂b t x

theorem scalar {f v : ℝ → ℝ} {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (init : f 0 ≤ 0) (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (v t) t)
    (ineq : ∀ t ∈ Ioo (0:ℝ) 1, v t ≤ L*(B-f t)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    f s ≤ B-B/exp L := by
  let g := fun t => exp (L*t)*(f t-B)
  have der (t) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (exp (L*t)*L*(f t-B)+exp (L*t)*v t) t := by
    simpa only [mul_one] using!
      (((hasDerivAt_id' t).const_mul L).exp.mul ((hd t ht).sub_const B))
  have anti : AntitoneOn g (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hc.sub continuousOn_const)
    · rw [interior_Icc]
      intro t ht
      exact (der t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(der t ht).deriv]
      linarith [mul_le_mul_of_nonneg_left (ineq t ht) (exp_pos (L*t)).le]
  have k := anti (left_mem_Icc.mpr zero_le_one) hs hs.1
  simp only [g,mul_zero,exp_zero,one_mul] at k
  have e : B/exp (L*s) ≤ B-f s := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith
  have a : exp (L*s) ≤ exp L := exp_le_exp.mpr (mul_le_of_le_one_right hL hs.2)
  linarith [div_le_div_of_nonneg_left hB (exp_pos _) a]

structure Kernel (b : ℝ → X → Measure X) (L : ℝ) : Prop where
  positive : 0 ≤ L
  finite : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, IsFiniteMeasure (b t x)
  rate : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, (b t x).real univ ≤ L

variable {b : ℝ → X → Measure X} {u src : ℝ → X → ℝ} {L M : ℝ}

theorem maximum (k : Kernel b L) (bd : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, u t x ≤ M)
    (init : ∀ x, u 0 x ≤ 0)
    (cont : ∀ x, ContinuousOn (fun t => u t x) (Icc 0 1))
    (int : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, Integrable (fun y => u t y-u t x) (b t x))
    (eq : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, HasDerivAt (fun s => u s x) (jump b u t x + src t x) t)
    (neg : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, src t x ≤ 0) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ x, u t x ≤ 0 := by
  let S := insert 0 {y | ∃ t ∈ Icc (0:ℝ) 1, ∃ x, u t x = y}
  have z : (0:ℝ) ∈ S := mem_insert _ _
  have up : BddAbove S := by
    refine ⟨max 0 M,?_⟩
    rintro _ (rfl|⟨t,ht,x,rfl⟩)
    · exact le_max_left _ _
    · exact (bd t ht x).trans (le_max_right _ _)
  let B := sSup S
  have hB : 0 ≤ B := le_csSup up z
  have f (t) (ht : t ∈ Icc (0:ℝ) 1) (x) : u t x ≤ B :=
    le_csSup up (Or.inr ⟨t,ht,x,rfl⟩)
  have d : B ≤ B-B/exp L := by
    refine csSup_le (Set.nonempty_of_mem z) ?_
    rintro _ (rfl|⟨s,hs,x,rfl⟩)
    · exact sub_nonneg.mpr (div_le_self hB (one_le_exp_iff.mpr k.positive))
    · apply scalar k.positive hB (init x) (cont x) (v:=fun t => jump b u t x + src t x)
        (fun t ht => eq t ht x) _ hs
      intro t ht
      have m := Ioo_subset_Icc_self ht
      let := k.finite t ht x
      have e := integral_mono (int t ht x) (integrable_const (B-u t x))
        (fun y => sub_le_sub_right (f t m y) _)
      rw [integral_const,smul_eq_mul] at e
      apply (add_le_of_nonpos_right (neg t ht x)).trans
      exact e.trans (mul_le_mul_of_nonneg_right (k.rate t ht x) (sub_nonneg.mpr (f t m x)))
  have h : B ≤ 0 := by
    by_contra! a
    linarith [div_pos a (exp_pos L)]
  exact fun t ht x => (f t ht x).trans h




/-- The estimate is independent of L. In particular the rate can grow
with the volume. The initial quantity may be a normalized seventh derivative. -/
theorem contraction {A C : ℝ} (k : Kernel b L)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (bd : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |u t x| ≤ M)
    (init : ∀ x, |u 0 x| ≤ A)
    (cont : ∀ x, ContinuousOn (fun t => u t x) (Icc 0 1))
    (int : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, Integrable (fun y => u t y-u t x) (b t x))
    (eq : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, HasDerivAt (fun s => u s x) (jump b u t x + src t x) t)
    (cost : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, |src t x| ≤ C) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |u t x| ≤ A+C*t := by
  have aux (d : ℝ) (e : |d| = 1) : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, d*u t x-(A+C*t) ≤ 0 := by
    let v := fun t x => d*u t x-(A+C*t)
    have s (z : ℝ) : d*z ≤ |z| := (le_abs_self _).trans (by rw [abs_mul,e,one_mul])
    have diff (t : ℝ) (x : X) :
        (fun y => v t y - v t x) = fun y => d*(u t y-u t x) := by
      funext y
      unfold v
      ring
    apply maximum (u:=v) (M:=M) (src:=fun t x => d*src t x-C) k
    · intro t ht x
      unfold v
      exact (sub_le_self _ (add_nonneg ha (mul_nonneg hc ht.1))).trans ((s _).trans (bd _ ht x))
    · intro x
      unfold v
      rw [mul_zero,add_zero,sub_nonpos]
      exact (s _).trans (init x)
    · intro x
      exact (continuousOn_const.mul (cont x)).sub
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    · intro t ht x
      rw [diff]
      exact (int t ht x).const_mul d
    · intro t ht x
      have h : jump b v t x = d*jump b u t x := by
        unfold jump
        rw [diff,integral_const_mul]
      rw [h,show d*jump b u t x + (d*src t x-C) = d*(jump b u t x + src t x)-C by ring]
      simpa only [mul_one] using! (((eq t ht x).const_mul d).sub
        (((hasDerivAt_id' t).const_mul C).const_add A))
    · intro t ht x
      exact sub_nonpos.mpr ((s _).trans (cost t ht x))
  intro t ht x
  have lo := aux (-1) (by norm_num) t ht x
  have hi := aux 1 (by norm_num) t ht x
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end SunHu.Jump
