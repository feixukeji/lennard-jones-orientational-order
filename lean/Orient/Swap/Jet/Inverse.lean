import Orient.Swap.Jet.Germ

/-! Relative cost of the reciprocal through an arbitrary derivative order.
The positive normalization at the identity is paid just once. -/
noncomputable section
open Filter Topology
namespace Orient.Swap.Jet

variable {X : Cloud} {f g : Fun} {A R : ℝ} {d k : ℕ}

lemma zero_bound (X : Cloud) (k : ℕ) : Bound X k (fun _ => 0) 0 := by
  induction k with
  | zero => rw [Bound,abs_zero]
  | succ k ih =>
    rw [Bound]
    refine ⟨by simp,fun i _ => .of_forall fun _ => differentiableAt_const _,fun i _ => ?_⟩
    exact ih.congr (.of_forall fun u => by simp [diff])

def invDegree (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => k+(k+(d+invDegree d k)+invDegree d k)

lemma inverse (r : 2 ≤ R) (pos : 0 < g id) (nz : ∀ᶠ u in 𝓝 (id : Map), g u ≠ 0)
    (h : Bound X k g (R^d*g id)) :
    Bound X k (fun u => (g u)⁻¹) (R^(invDegree d k)*(g id)⁻¹) := by
  have rp : 0 < R := by linarith
  have e (k) : |(g id)⁻¹| ≤ R^(invDegree d k)*(g id)⁻¹ := by
    rw [abs_of_pos (by positivity)]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  induction k with
  | zero => exact e 0
  | succ k ih =>
    have inv := ih h.down
    rw [Bound] at h ⊢
    refine ⟨e _,fun i hi => ?_,fun i hi => ?_⟩
    · filter_upwards [h.2.1 i hi,nz] with u hu ne
      exact hu.inv (by simpa using ne)
    have h₁ := ((h.2.2 i hi).neg.mul inv).mul inv
    refine (h₁.weaken ?_).congr ?_
    · have le : (2:ℝ)^k ≤ R^k := by gcongr
      refine le_trans (mul_le_mul le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity :
          0 ≤ R^d*g id * (R^(invDegree d k)*(g id)⁻¹)))
          (by positivity : 0 ≤ R^(invDegree d k)*(g id)⁻¹)) (by positivity) (by positivity)) ?_
      rw [invDegree,pow_add,pow_add,pow_add,pow_add]
      exact le_of_eq (by field_simp)
    filter_upwards [h.2.1 i hi,nz] with u hu ne
    have eq := (hu.hasDerivAt.inv (by simpa using ne)).deriv
    rw [at_zero] at eq
    exact Eq.trans (by dsimp only [diff]; ring) eq.symm

lemma quotient (r : 2 ≤ R) (pos : 0 < g id) (nz : ∀ᶠ u in 𝓝 (id : Map), g u ≠ 0)
    (num : Bound X k f (A*|f id|)) (den : Bound X k g (R^d*g id)) :
    Bound X k (fun u => f u*(g u)⁻¹) (R^(k+invDegree d k) * A * |f id*(g id)⁻¹|) := by
  refine (num.mul (inverse r pos nz den)).weaken ?_
  have rp : 0 < R := by linarith
  rw [abs_mul,abs_of_pos (inv_pos.mpr pos),pow_add]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) r k)
    (mul_nonneg num.nonneg (by positivity))).trans_eq ?_
  ring

end Orient.Swap.Jet
