import Orient.Vib.Gra.Walk

/-! Average a path over initial spokes and its reflection. At each
position the path sees each directed edge exactly once per orientation,
even when there is holonomy. Invalid starts are deleted at the end. -/
noncomputable section
open LJ LJ.Local Finset
namespace Orient.Vib

structure PathData (E : Type) where
  n : ℕ
  d : ℕ → Plane
  unit : ∀ j < n, ‖d j‖ = 1
  α : E → ℝ
  γ : E → ℝ
  ω : E → ℝ
  perm : ℕ → Equiv.Perm E

namespace PathData
variable {E : Type} [Fintype E] (a : PathData E)

def u (e : E) (j : ℕ) :=
  a.α (a.perm j e) • a.d j + a.γ (a.perm j e) • rotJ (a.d j)

def angle (e : E) (j : ℕ) := a.ω (a.perm j e)
def price (e : E) := pathCost (a.u e) (a.angle e) a.n
def energy := ∑ e, (a.α e ^ 2 + a.γ e ^ 2 + a.ω e ^ 2)

def linear (e : E) := ∑ j ∈ range a.n,
  (a.u e j + cumulative (a.angle e) j • rotJ (a.d j))

def offset (e : E) := ∑ j ∈ range a.n,
  (rotP (cumulative (a.angle e) j) (a.d j+a.u e j)-a.d j)

def mirror (p : ℕ → Equiv.Perm E) : PathData E :=
  {a with γ := -a.γ, ω := -a.ω, perm := p}

omit [Fintype E] in
lemma err_sq (e : E) {j : ℕ} (hj : j < a.n) :
    ‖a.u e j‖^2 = a.α (a.perm j e)^2 + a.γ (a.perm j e)^2 := by
  have zero : inner ℝ (a.d j) (rotJ (a.d j)) = 0 := by
    rw [inner_coord,rotJ_apply0,rotJ_apply1]; ring
  rw [u,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,zero,norm_smul,
    norm_smul,rotJ.norm_map,a.unit j hj,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_one,mul_one,sq_abs,sq_abs]
  ring

theorem price_bound : ∑ e, a.price e^2 ≤ 2*(a.n:ℝ)^2*a.energy := by
  refine (sum_le_sum (s := univ) fun e _ =>
    path_cost_sq a.n (a.u e) (a.angle e)).trans_eq ?_
  rw [← mul_sum,sum_comm]
  have w (j) (hj : j ∈ range a.n) :
      (∑ e, 2*(‖a.u e j‖^2+(a.angle e j)^2)) = 2*a.energy := by
    simp_rw [a.err_sq _ (mem_range.mp hj),angle]
    rw [← mul_sum]
    exact congrArg (2*·) (Equiv.sum_comp (a.perm j) (fun e => a.α e^2+a.γ e^2+a.ω e^2))
  rw [sum_congr rfl w,sum_const,card_range,nsmul_eq_mul]
  ring

lemma linear_total :
    ∑ e, a.linear e = ∑ j ∈ range a.n,
      ((∑ e, a.α e) • a.d j + (∑ e, a.γ e) • rotJ (a.d j) +
       ((j:ℝ)*∑ e, a.ω e) • rotJ (a.d j)) := by
  unfold linear
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have w : ∑ e, cumulative (a.angle e) j = (j:ℝ)*∑ e, a.ω e := by
    unfold cumulative angle
    rw [sum_comm]
    simp only [Equiv.sum_comp,sum_const,card_range,nsmul_eq_mul]
  simp only [u,sum_add_distrib,← sum_smul,Equiv.sum_comp,w]

theorem cancel (p : ℕ → Equiv.Perm E) :
    (∑ e, a.linear e) + (∑ e, (a.mirror p).linear e) =
      (2*(∑ e, a.α e)) • ∑ j ∈ range a.n, a.d j := by
  rw [a.linear_total,(a.mirror p).linear_total]
  simp only [mirror,Pi.neg_apply,sum_neg_distrib,mul_neg,neg_smul,smul_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [two_mul,add_smul]
  abel

omit [Fintype E] in
lemma linear_price (e : E) : ‖a.linear e‖ ≤ (1+a.n)*a.price e := by
  have w (j : ℕ) (hj : j ∈ range a.n) :
      ‖a.u e j + cumulative (a.angle e) j • rotJ (a.d j)‖ ≤
        ‖a.u e j‖ + |a.angle e j| + a.price e := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,rotJ.norm_map,a.unit j (mem_range.mp hj),mul_one,Real.norm_eq_abs]
    apply add_le_add (le_add_of_nonneg_right (abs_nonneg _))
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hj).le)
      (fun i _ _ => abs_nonneg (a.angle e i))).trans ?_
    exact sum_le_sum fun i _ => le_add_of_nonneg_left (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((sum_le_sum w).trans_eq ?_)
  rw [sum_add_distrib (f := fun j => ‖a.u e j‖ + |a.angle e j|),
    sum_const,card_range,nsmul_eq_mul,add_mul,one_mul]
  rfl

lemma missing (s : Finset E) :
    ‖∑ e ∈ s, a.linear e‖ ≤ (1+a.n)*(s.card + 2*(a.n:ℝ)^2*a.energy) := by
  have w := sum_le_sum (s := s) (fun e _ => show a.price e ≤ 1+a.price e^2 by
    linarith [sq_nonneg (a.price e-1),sq_nonneg (a.price e)])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at w
  have r := sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => sq_nonneg (a.price i))
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun e _ => a.linear_price e)).trans ?_)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact w.trans (add_le_add_right (r.trans a.price_bound) _)

def charge (s : Finset E) :=
  10*(a.n:ℝ)^3*a.energy + (1+(a.n:ℝ))*(s.card+2*(a.n:ℝ)^2*a.energy)

lemma path_bound [DecidableEq E] (s : Finset E) :
    ‖(∑ e ∈ sᶜ, a.offset e) - ∑ e, a.linear e‖ ≤ a.charge s := by
  have h : ‖(∑ e ∈ sᶜ, a.offset e) - ∑ e ∈ sᶜ, a.linear e‖ ≤ 10*(a.n:ℝ)^3*a.energy := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun e _ =>
      path_error a.n a.d (a.u e) (a.angle e) a.unit)).trans ?_)
    change ∑ e ∈ sᶜ, (a.n:ℝ)*(5*a.price e^2) ≤ _
    rw [← mul_sum,← mul_sum]
    have r := sum_le_sum_of_subset_of_nonneg (subset_univ sᶜ)
      (fun i _ _ => sq_nonneg (a.price i))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (r.trans a.price_bound) (by norm_num : (0:ℝ) ≤ 5)) (Nat.cast_nonneg a.n)).trans_eq (by ring)
  rw [← sum_add_sum_compl s a.linear,add_comm (∑ e ∈ s, a.linear e),← sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add h (a.missing s))

theorem reflected_bound [DecidableEq E] (p : ℕ → Equiv.Perm E) (s t : Finset E) :
    ‖((∑ e ∈ sᶜ, a.offset e) + ∑ e ∈ tᶜ, (a.mirror p).offset e) -
      (2*(∑ e, a.α e)) • ∑ j ∈ range a.n, a.d j‖ ≤ a.charge s+a.charge t := by
  have e : (a.mirror p).charge t = a.charge t := by
    simp only [charge,mirror,energy,Pi.neg_apply,neg_sq]
  rw [← a.cancel p,add_sub_add_comm,← e]
  exact (norm_add_le _ _).trans (add_le_add (a.path_bound s) ((a.mirror p).path_bound t))

end PathData
end Orient.Vib
