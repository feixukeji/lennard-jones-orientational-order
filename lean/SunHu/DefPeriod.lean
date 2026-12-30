import SunHu.DefFourier

/-! Positive definiteness survives periodization. Use growing square
blocks of copies. A fixed period offset loses a vanishing fraction of
pairs at the boundary, uniformly dominated by the summable row. -/
open LJ Filter Topology Finset Real
open scoped Classical
noncomputable section
namespace SunHu.Defect.Kernel
abbrev Index := ℤ × ℤ

def kept (n : ℕ) (d : Index) := (block n).filter (fun z => z-d ∈ block n)
def frac (n : ℕ) (d : Index) : ℝ := (kept n d).card/(n:ℝ)^2

theorem frac_le (n : ℕ) (d : Index) : frac n d ≤ 1 := by
  apply div_le_one_of_le₀ _ (sq_nonneg _)
  exact_mod_cast (card_filter_le (block n) _).trans (card_block n).le

theorem frac_limit (d : Index) : Tendsto (fun n => frac n d) atTop (𝓝 1) := by
  have a (n : ℕ) : ((kept n d).card:ℝ) + Gen.exits (block n) d = (n:ℝ)^2 := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=block n)
      (fun z => z-d ∈ block n)).trans (card_block n)
  have t : Tendsto (fun n : ℕ => (Gen.exits (block n) d : ℝ)/(n:ℝ)^2) atTop (𝓝 0) := by
    have r := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (2*Gen.supN d:ℝ)
    rw [mul_zero] at r
    apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ r
    filter_upwards [eventually_gt_atTop 0] with n hn
    have p : 0 < (n:ℝ) := by exact_mod_cast hn
    have e : (Gen.exits (block n) d:ℝ) ≤ (2*Gen.supN d*n:ℝ) := by
      exact_mod_cast (Gen.exits_block n d).1
    rw [div_le_iff₀ (sq_pos_of_pos p)]
    apply e.trans
    exact le_of_eq (by field_simp)
  have e := t.const_sub 1
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  dsimp only [frac]
  field_simp
  linarith [a n]

def replicate (n : ℕ) (f : Index → ℝ) :=
  (∑ l ∈ block n, ∑ k ∈ block n, f (l-k))/(n:ℝ)^2

theorem replicate_id (n : ℕ) {f : Index → ℝ} (h : Summable f) :
    replicate n f = ∑' d : Index, frac n d*f d := by
  let W := fun l d : Index => if l-d ∈ block n then f d else 0
  have i (l : Index) (_ : l ∈ block n) : Summable (W l) :=
    Summable.of_norm_bounded h.norm (fun d => by unfold W; split <;> simp)
  have e (l : Index) (_ : l ∈ block n) :
      ∑ k ∈ block n, f (l-k) = ∑' d, W l d := by
    rw [←(Equiv.subLeft l).tsum_eq (W l)]
    simp only [W,Equiv.subLeft_apply,sub_sub_cancel]
    rw [tsum_eq_sum (s:=block n) (fun d hd => ite_eq_right hd)]
    exact sum_congr rfl (fun d hd => (ite_eq_left hd).symm)
  rw [replicate,sum_congr rfl e,←Summable.tsum_finsetSum i,←tsum_div_const]
  apply tsum_congr
  intro d
  unfold W frac kept
  rw [←sum_filter,sum_const,nsmul_eq_mul,div_mul_eq_mul_div]

theorem replicate_limit {f : Index → ℝ} (h : Summable f) :
    Tendsto (fun n => replicate n f) atTop (𝓝 (∑' d, f d)) := by
  simp_rw [replicate_id _ h]
  apply tendsto_tsum_of_dominated_convergence h.norm
  · intro d
    simpa only [one_mul] using (frac_limit d).mul_const (f d)
  · apply Eventually.of_forall
    intro n d
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by unfold frac; positivity : 0 ≤ frac n d)]
    exact mul_le_of_le_one_left (norm_nonneg _) (frac_le _ _)


def periodized (H : Plane → ℝ) (Γ : Index →+ Plane) (x y : Plane) :=
  ∑' d, H (x-y + Γ d)

def localK (H : Plane → ℝ) (Γ : Index →+ Plane) (n : ℕ) (x y : Plane) :=
  replicate n (fun d => H (x-y + Γ d))

variable {H : Plane → ℝ} {Γ : Index →+ Plane}

theorem replicate_psd (h : PSD (fun x y => H (x-y))) (n : ℕ) :
    PSD (localK H Γ n) := by
  intro ι _ x w
  let Y := fun p : ι × ↥(block n) => x p.1 + Γ p.2.val
  let W := fun p : ι × ↥(block n) => w p.1
  have a := h _ Y W
  have eq : pair (localK H Γ n) x w =
      pair (fun x y => H (x-y)) Y W / (n:ℝ)^2 := by
    unfold pair field Y W localK replicate
    simp only [Fintype.sum_prod_type,map_sub]
    simp only [sum_div, mul_sum,←mul_div_assoc]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    conv_lhs => rw [sum_comm,←sum_coe_sort]
    apply sum_congr rfl
    intro k _
    rw [←sum_coe_sort]
    apply sum_congr rfl
    intro l _
    rw [add_sub_add_comm]
  rw [eq]
  exact div_nonneg a (sq_nonneg _)

theorem period_psd (h : PSD (fun x y => H (x-y)))
    (summ : ∀ z, Summable fun d => H (z + Γ d)) : PSD (periodized H Γ) := by
  intro ι _ x w
  have t : Tendsto (fun n => pair (localK H Γ n) x w)
      atTop (𝓝 (pair (periodized H Γ) x w)) := by
    unfold pair field localK periodized
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro j _
    exact (replicate_limit (summ (x j-x i))).const_mul _
  exact ge_of_tendsto t (Eventually.of_forall fun n => replicate_psd h n ι x w)

theorem period_symm (h : ∀ x, H (-x) = H x) (Γ : Index →+ Plane) (x y : Plane) :
    periodized H Γ x y = periodized H Γ y x := by
  unfold periodized
  conv_rhs => rw [←(Equiv.neg Index).tsum_eq]
  apply tsum_congr
  intro d
  simp only [Equiv.neg_apply,map_neg]
  rw [show y-x + -Γ d = -(x-y+Γ d) by abel,h]

end SunHu.Defect.Kernel
