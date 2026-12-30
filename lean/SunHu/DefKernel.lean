import SunHu.DefLedgerBuild
import SunHu.Area

/-! A positive-kernel approach to the uncovered-area bound in Lemma
4.1. Finite positive definiteness extends to diffuse charges by
integrating over a finite sample and letting its size grow. -/
open Real MeasureTheory Filter Topology Finset
noncomputable section
namespace SunHu.Defect.Kernel

variable {α ι κ : Type} [Fintype ι] [Fintype κ]

def field (H : α → α → ℝ) (x : ι → α) (w : ι → ℝ) (z : α) :=
  ∑ i, w i*H (x i) z
def pair (H : α → α → ℝ) (x : ι → α) (w : ι → ℝ) :=
  ∑ i, w i*field H x w (x i)

def PSD (H : α → α → ℝ) := ∀ (ι : Type) [Fintype ι], ∀ x : ι → α, ∀ w, 0 ≤ pair H x w

/-- Nonnegative quadratic energy after adding arbitrary finite signed
charges to the current source. -/
def Safe (H : α → α → ℝ) (s : ℝ) (F : α → ℝ) :=
  ∀ (ι : Type) [Fintype ι], ∀ x : ι → α, ∀ w,
    0 ≤ s + 2*(∑ i, w i*F (x i)) + pair H x w

variable {H : α → α → ℝ} {F : α → ℝ} {s : ℝ}

theorem safe_zero (h : PSD H) : Safe H 0 (fun _ => 0) := by
  intro ι _ x w
  simpa using h ι x w

theorem safe_base (h : Safe H s F) : 0 ≤ s := by
  simpa [pair] using h Empty Empty.elim (fun _ => 0)

theorem field_add (H : α → α → ℝ) (x : ι → α) (w : ι → ℝ)
    (y : κ → α) (v : κ → ℝ) (z : α) :
    field H (Sum.elim x y) (Sum.elim w v) z = field H x w z + field H y v z := by
  simp [field,Fintype.sum_sum_type]

theorem cross (symm : ∀ a b, H a b = H b a) (x : ι → α) (w : ι → ℝ)
    (y : κ → α) (v : κ → ℝ) :
    ∑ i, w i*field H y v (x i) = ∑ j, v j*field H x w (y j) := by
  simp only [field,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [symm (y j)]
  ring

theorem pair_add (symm : ∀ a b, H a b = H b a) (x : ι → α) (w : ι → ℝ)
    (y : κ → α) (v : κ → ℝ) :
    pair H (Sum.elim x y) (Sum.elim w v) =
    pair H x w + pair H y v + 2*(∑ i, w i*field H y v (x i)) := by
  simp only [pair,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,field_add,
    mul_add,sum_add_distrib]
  rw [cross symm x w y v]
  ring

theorem Safe.insert (h : Safe H s F) (symm : ∀ a b, H a b = H b a)
    (y : κ → α) (v : κ → ℝ) :
    Safe H (s + 2*(∑ j, v j*F (y j)) + pair H y v)
      (fun z => F z + field H y v z) := by
  intro ι _ x w
  have a := h _ (Sum.elim x y) (Sum.elim w v)
  rw [pair_add symm x w y v] at a
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at a
  simp only [mul_add,sum_add_distrib]
  linarith

theorem Safe.atom (h : Safe H s F) (symm : ∀ a b, H a b = H b a)
    (x : α) (r : ℝ) :
    Safe H (s+2*r*F x + r^2*H x x) (fun z => F z + r*H x z) := by
  have q := h.insert symm (fun _ : Unit => x) (fun _ => r)
  simpa [field,pair,sq,mul_assoc] using q


variable [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]

structure Rows (ν : Measure α) (H : α → α → ℝ) : Prop where
  symmetric : ∀ x y, H x y = H y x
  diag : Integrable (fun x => H x x) ν
  row : ∀ x, Integrable (H x) ν
  total : Integrable (fun x => ∫ y, H x y ∂ν) ν

theorem Safe.samples (h : Safe H s F) (r : Rows ν H) (i : Integrable F ν)
    (n : ℕ) (a : ℝ) :
    0 ≤ s + 2*n*a*(∫ x, F x ∂ν) +
      n*a^2*ν.real Set.univ*(∫ x, H x x ∂ν) +
      n*(n-1:ℝ)*a^2*(∫ x, ∫ y, H x y ∂ν ∂ν) := by
  by_cases z : ν = 0
  · subst ν
    simpa using safe_base h
  have p : 0 < ν.real Set.univ :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt
      ((measureReal_eq_zero_iff).mp ·) (mt Measure.measure_univ_eq_zero.mp z)))
  let V := ν.real Set.univ
  let d := ∫ x, H x x ∂ν
  let m := ∫ x, ∫ y, H x y ∂ν ∂ν
  induction n generalizing s F with
  | zero => simpa using safe_base h
  | succ n ih =>
    let C := s + 2*n*a*(∫ x, F x ∂ν) + n*a^2*V*d + n*(n-1:ℝ)*a^2*m
    let t := a*V
    have f (x) : 0 ≤ C + 2*t*F x + t^2*H x x + 2*n*a*t*(∫ y, H x y ∂ν) := by
      have b := ih (h.atom r.symmetric x t) (i.add ((r.row x).const_mul t))
      rw [integral_add i ((r.row x).const_mul t),integral_const_mul] at b
      unfold C V m d
      linarith
    have a1 := (integrable_const (μ:=ν) C).add (i.const_mul (2*t))
    have a2 := a1.add (r.diag.const_mul (t^2))
    have y := integral_nonneg (μ:=ν) (f:=fun x => C + 2*t*F x + t^2*H x x +
      2*n*a*t*(∫ y, H x y ∂ν)) f
    have b1 : Integrable (fun x => C + 2*t*F x) ν := a1
    have b2 : Integrable (fun x => C + 2*t*F x + t^2*H x x) ν := a2
    rw [integral_add b2 (r.total.const_mul _),integral_add b1 (r.diag.const_mul _),
      integral_add (integrable_const _) (i.const_mul _),integral_const,smul_eq_mul,
      integral_const_mul,integral_const_mul,integral_const_mul] at y
    apply nonneg_of_mul_nonneg_left _ p
    unfold C t V d m at y
    rw [Nat.cast_succ]
    linarith

theorem Safe.diffuse (h : Safe H s F) (r : Rows ν H) (i : Integrable F ν)
    (a : ℝ) :
    0 ≤ s + 2*a*(∫ x, F x ∂ν) + a^2*(∫ x, ∫ y, H x y ∂ν ∂ν) := by
  let m := ∫ x, ∫ y, H x y ∂ν ∂ν
  let A := a^2*(ν.real Set.univ*(∫ x, H x x ∂ν)-m)
  let B := s + 2*a*(∫ x, F x ∂ν) + a^2*m
  have z : Tendsto (fun n : ℕ => B+A/n) atTop (𝓝 B) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x:=A)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add B
  apply ge_of_tendsto z
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_trans (h.samples r i n (a/n))
  unfold A B m
  apply le_of_eq
  field_simp
  ring


omit [IsFiniteMeasure ν] in
theorem row_int (r : Rows ν H) (x : ι → α) (w : ι → ℝ) :
    Integrable (field H x w) ν :=
  integrable_finsetSum univ (fun i _ => (r.row (x i)).const_mul _)

omit [IsFiniteMeasure ν] in
theorem row_mean (r : Rows ν H) (x : ι → α) (w : ι → ℝ) :
    (∫ y, field H x w y ∂ν) = ∑ i, w i * ∫ y, H (x i) y ∂ν := by
  unfold field
  rw [integral_finsetSum _ (fun i _ => (r.row _).const_mul _)]
  simp only [integral_const_mul]

/-- Adding a uniform charge of signed density a preserves positivity
against every finite subsequent set of charges. -/
theorem Safe.extend (h : Safe H s F) (r : Rows ν H) (i : Integrable F ν)
    (a : ℝ) :
    Safe H (s + 2*a*(∫ x, F x ∂ν) + a^2*(∫ x, ∫ y, H x y ∂ν ∂ν))
      (fun z => F z + a*(∫ y, H z y ∂ν)) := by
  intro κ _ x w
  have p : Integrable (fun z => F z + field H x w z) ν := i.add (row_int r x w)
  have t := (h.insert r.symmetric x w).diffuse r p a
  rw [integral_add i (row_int r x w),row_mean r x w] at t
  simp_rw [mul_add,mul_left_comm (w _ : ℝ) a,sum_add_distrib,←mul_sum]
  linarith

def discrepancy (H : α → α → ℝ) (x : ι → α) (k V : ℝ) :=
  pair H x (fun _ => 1) - 2*k*(Fintype.card ι:ℝ) + k*V

theorem PSD.center (p : PSD H) (r : Rows ν H) (x : ι → α)
    {k : ℝ} (mean : ∀ z, (∫ y, H z y ∂ν) = k) :
    Safe H (discrepancy H x k (ν.real Set.univ)) (fun y => field H x (fun _ => 1) y-k) := by
  have q := (safe_zero p).insert r.symmetric x (fun _ => 1)
  simp only [mul_zero,sum_const_zero,add_zero,zero_add] at q
  have z := q.extend r (row_int r _ _) (-1)
  simp only [row_mean r,mean,integral_const,smul_eq_mul,one_mul,sum_const,card_univ,nsmul_eq_mul,
    neg_mul,←sub_eq_add_neg] at z
  convert z using 1
  unfold discrepancy
  ring


theorem Rows.of_bound {K : ℝ} (sym : ∀ x y, H x y = H y x)
    (m : Measurable (Function.uncurry H)) (k : ∀ x y, |H x y| ≤ K) :
    Rows ν H := by
  have t : Integrable (Function.uncurry H) (ν.prod ν) :=
    Integrable.of_bound m.aestronglyMeasurable K (ae_of_all _ fun z => k z.1 z.2)
  exact ⟨sym,Integrable.of_bound (m.comp
    (measurable_id.prodMk measurable_id)).aestronglyMeasurable K
    (ae_of_all _ fun z => k z z), fun x => Integrable.of_bound
      (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable K
      (ae_of_all _ fun z => k x z), t.integral_prod_left⟩

theorem PSD.hole (p : PSD H) (r : Rows ν H) (x : ι → α)
    {k D : ℝ} (kp : 0 < k) (dp : 0 < D)
    (mean : ∀ z, (∫ y, H z y ∂ν) = k)
    (row_bound : ∀ z, (∫ y, |H z y| ∂ν) ≤ D)
    {A : Set α} (m : MeasurableSet A) (t : Rows (ν.restrict A) H)
    (gap : ∀ y ∈ A, field H x (fun _ => 1) y ≤ k/2) :
    k^2/(4*D)*ν.real A ≤ discrepancy H x k (ν.real Set.univ) := by
  let F := fun y => field H x (fun _ => 1) y-k
  let L := fun z => ∫ y in A, H z y ∂ν
  have i : Integrable F (ν.restrict A) :=
    (row_int t _ _).sub (integrable_const _)
  have z := (p.center r x mean).diffuse t i (k/(2*D))
  have a : (∫ y in A, F y ∂ν) ≤ ν.real A*(-k/2) := by
    rw [←smul_eq_mul,←setIntegral_const (s:=A)]
    apply setIntegral_mono_on i integrableOn_const m
    exact fun _ h => by unfold F;linarith [gap _ h]
  have b : (∫ y in A, L y ∂ν) ≤ ν.real A*D := by
    rw [←smul_eq_mul,←setIntegral_const (s:=A)]
    apply setIntegral_mono_on t.total integrableOn_const m
    intro y _
    apply le_trans (le_abs_self _)
    apply le_trans (abs_integral_le_integral_abs)
    exact (setIntegral_le_integral (r.row y).abs (ae_of_all _ fun _ => abs_nonneg _)).trans
      (row_bound y)
  have u := mul_le_mul_of_nonneg_left a (show 0 ≤ 2*(k/(2*D)) by positivity)
  have w := mul_le_mul_of_nonneg_left b (show 0 ≤ (k/(2*D))^2 by positivity)
  unfold L at w
  unfold F at u
  have eq : 2*(k/(2*D))*(ν.real A*(-k/2))+(k/(2*D))^2*(ν.real A*D) =
      -(k^2/(4*D)*ν.real A) := by field_simp;ring
  linarith only [z,u,w,eq]

end SunHu.Defect.Kernel
