import Orient.Thin.Tensor

open LJ
namespace Orient.Thin

/-- A term with `k` blocks has `k` inner derivatives. Splitting the exponent
using nonnegative powers keeps the estimate valid at `t = 0`. -/
private lemma rpow_jet_term {β t C a : ℝ} {k : ℕ}
    (hβ : 8 ≤ β) (ht : 0 ≤ t) (htC : t ≤ C) (ha : 0 < a) (ha1 : a ≤ 1)
    (hk : 0 < k) (hk7 : k ≤ 7) :
    ‖iteratedFDeriv ℝ k (fun u : ℝ => u ^ β) t‖ * (C*a)^k ≤
      C^7 * β^7 * a * t^(β - 7) := by
  have hC := ht.trans htC
  have hβ1 : 1 ≤ β := by linarith
  have hcoeff : ‖(descPochhammer ℝ k).eval β‖ ≤ β^7 := by
    rw [descPochhammer_eval_eq_prod_range, norm_prod]
    calc
      _ ≤ ∏ _i ∈ Finset.range k, β := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
        have hi7 : (i : ℝ) ≤ 7 := by exact_mod_cast (Finset.mem_range.mp hi).le.trans hk7
        rw [Real.norm_of_nonneg (by linarith : 0 ≤ β - (i : ℝ))]
        exact sub_le_self _ (Nat.cast_nonneg _)
      _ ≤ β^7 := by
        rw [Finset.prod_const, Finset.card_range]
        exact pow_le_pow_right₀ hβ1 hk7
  have he : t ^ (β - k) = t ^ (β - 7) * t ^ (7 - k) := by
    rw [← Real.rpow_natCast t (7 - k),
      ← Real.rpow_add_of_nonneg ht (by linarith) (Nat.cast_nonneg _), Nat.cast_sub hk7]
    push_cast
    ring_nf
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht _),
    he, mul_pow]
  calc
    _ ≤ β^7 * (t^(β - 7) * C^(7 - k)) * (C^k * a) := by
      have hka := pow_le_of_le_one ha.le ha1 hk.ne'
      gcongr
    _ = C^7 * β^7 * a * t^(β - 7) := by
      have hpow : C^(7 - k) * C^k = C^7 := by rw [← pow_add, Nat.sub_add_cancel hk7]
      rw [← hpow]
      ac_rfl

theorem power_jets {C : ℝ} (hc : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ β : ℝ, 8 ≤ β → ∀ f : Plane → ℝ, ∀ x : Plane, ∀ a : ℝ,
      ContDiffAt ℝ 7 f x → (∀ y, 0 ≤ f y) → f x ≤ C → 0 < a → a ≤ 1 →
      (∀ j : ℕ, 1 ≤ j → j ≤ 7 → ‖iteratedFDeriv ℝ j f x‖ ≤ C*a) →
      ∀ j : ℕ, 1 ≤ j → j ≤ 7 →
        ‖iteratedFDeriv ℝ j (fun y => f y ^ β) x‖ ≤
          D * β^7 * a * (f x)^(β - 7) := by
  have hC := zero_lt_one.trans_le hc
  -- Adding a singleton embeds the partitions of order `j` into those of order `j+1`.
  have hcard : Monotone (fun j => Fintype.card (OrderedFinpartition j)) := by
    refine monotone_nat_of_le_succ fun j => Fintype.card_le_of_injective
      (fun c : OrderedFinpartition j => OrderedFinpartition.extendEquiv j ⟨c, none⟩) ?_
    exact fun _ _ e => congrArg Sigma.fst ((OrderedFinpartition.extendEquiv j).injective e)
  refine ⟨(Fintype.card (OrderedFinpartition 7) : ℝ) * C^7,
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (pow_pos hC _), ?_⟩
  intro β hβ f x a hf hnonneg hfx ha ha1 hderiv j hj hj7
  have hg : ContDiffAt ℝ 7 (fun t : ℝ => t ^ β) (f x) :=
    Real.contDiffAt_rpow_const_of_le (n := 7) (by norm_num; linarith)
  change ‖iteratedFDeriv ℝ j ((fun t : ℝ => t ^ β) ∘ f) x‖ ≤ _
  rw [iteratedFDeriv_comp hg hf (i := j) (by exact_mod_cast hj7),
    FormalMultilinearSeries.taylorComp]
  let B := C^7 * β^7 * a * (f x)^(β - 7)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B ?_).trans ?_)
  · intro c _
    unfold FormalMultilinearSeries.compAlongOrderedFinpartition ftaylorSeries
    refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
    have hp : (∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖) ≤ (C*a)^c.length := by
      calc
        _ ≤ ∏ _i : Fin c.length, C*a :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
            hderiv _ (c.partSize_pos i) ((c.partSize_le i).trans hj7)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
      (rpow_jet_term hβ (hnonneg x) hfx ha ha1 (c.length_pos hj) (c.length_le.trans hj7))
  · rw [nsmul_eq_mul, Finset.card_univ]
    have hB : 0 ≤ B := by
      have ht := hnonneg x
      have hβ0 : 0 < β := by linarith
      unfold B
      positivity
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard hj7)) hB).trans_eq ?_
    simp only [B, mul_assoc]

end Orient.Thin
