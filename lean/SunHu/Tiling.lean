import SunHu.Readout

/-! The block average in §9.4 really is the normalized marked count
in Dₛ, including when particles lie on cell boundaries. -/
open LJ LJ.Local LJ.LowStatement MeasureTheory Filter Topology Finset
open scoped ENNReal ComplexConjugate Classical
noncomputable section
namespace SunHu

def bin (x : Plane) := (⌊x 0⌋₊,⌊x 1⌋₊)
def bins (k : ℕ) := range k ×ˢ range k

def Count (s : ℕ) (X : Config) : ℝ := ((tile s).points X).card
def G (l q : ℝ) (s : ℕ) (X : Config) : ℂ :=
  ∑ x ∈ (tile s).points X, b l q X x

theorem in_tile (s : ℝ) (X : Config) (x : Plane) :
    x ∈ (tile s).points X ↔ x ∈ X.1 ∧ (0 ≤ x 0 ∧ x 0 < s) ∧ (0 ≤ x 1 ∧ x 1 < s) := by
  rw [Window.mem_points]
  change _ ∧ (∀ i : Fin 2, (0:ℝ) ≤ x i ∧ x i < 0+s) ↔ _
  simp only [zero_add, Fin.forall_fin_two]

theorem bin_mem {s : ℕ} {X : Config} {x : Plane} (hx : x ∈ (tile s).points X) :
    bin x ∈ bins s := by
  obtain ⟨_,⟨a,b⟩,c,d⟩ := (in_tile _ _ _).mp hx
  exact mem_product.mpr ⟨mem_range.mpr ((Nat.floor_lt a).mpr b),
    mem_range.mpr ((Nat.floor_lt c).mpr d)⟩

theorem unit_tile {s : ℕ} {u : ℕ × ℕ} (hu : u ∈ bins s) (X : Config) (x : Plane) :
    x ∈ (tile s).points X ∧ bin x = u ↔
    x + -grid u.1 u.2 ∈ (tile 1).points (X.shift (-grid u.1 u.2)) := by
  rw [in_tile,in_tile,Config.mem_shift]
  obtain ⟨a,b⟩ := mem_product.mp hu
  have i : (u.1:ℝ) + 1 ≤ s := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp a)
  have j : (u.2:ℝ) + 1 ≤ s := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp b)
  simp only [grid,PiLp.add_apply, PiLp.neg_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨h,⟨a0,_⟩,b0,_⟩,e⟩
    have e1 := (Nat.floor_eq_iff a0).mp (congrArg Prod.fst e)
    have e2 := (Nat.floor_eq_iff b0).mp (congrArg Prod.snd e)
    refine ⟨h,⟨?_,?_⟩,?_,?_⟩ <;> linarith
  · rintro ⟨h,⟨u0,u1⟩,v0,v1⟩
    have x0 : 0 ≤ x 0 := by linarith [Nat.cast_nonneg (α:=ℝ) u.1]
    have x1 : 0 ≤ x 1 := by linarith [Nat.cast_nonneg (α:=ℝ) u.2]
    refine ⟨⟨h,⟨x0,by linarith⟩,x1,by linarith⟩,Prod.ext ?_ ?_⟩
    · exact (Nat.floor_eq_iff x0).mpr ⟨by linarith,by linarith⟩
    · exact (Nat.floor_eq_iff x1).mpr ⟨by linarith,by linarith⟩

theorem tile_sum {E : Type*} [AddCommMonoid E]
    (w : Config → Plane → E)
    (cov : ∀ (S : Config) (x y : Plane), w (S.shift y) (x+y) = w S x)
    (s : ℕ) (X : Config) :
    ∑ x ∈ (tile s).points X, w X x =
    ∑ i ∈ range s, ∑ j ∈ range s, ∑ z ∈ (tile 1).points (X.shift (-grid i j)),
      w (X.shift (-grid i j)) z := by
  rw [← sum_fiberwise_of_maps_to (fun _ hx => bin_mem hx) (w X)]
  let inner := fun u : ℕ × ℕ => ∑ z ∈ (tile 1).points (X.shift (-grid u.1 u.2)),
      w (X.shift (-grid u.1 u.2)) z
  trans ∑ u ∈ bins s, inner u
  · apply sum_congr rfl
    intro u hu
    unfold inner
    refine sum_bij (fun x _ => x + -grid u.1 u.2) (fun x hx =>
         (unit_tile hu X x).mp (mem_filter.mp hx)) ?_ ?_ (fun x _ => (cov _ _ _).symm)
    · intro x _ y _ e
      exact add_right_cancel e
    · intro z hz
      refine ⟨z+grid u.1 u.2,mem_filter.mpr ((unit_tile hu X _).mpr ?_),?_⟩
      · simpa only [add_neg_cancel_right] using hz
      · simp
  · exact sum_product _ _ inner

theorem b_cov (l q : ℝ) (X : Config) (x y : Plane) :
    b l q (X.shift y) (x+y) = b l q X x := by
  simp only [b,Config.shift_shift,show y + -(x+y) = -x by abel]

theorem count_as_sum (s : ℕ) (X : Config) :
    Count s X = ∑ i ∈ range s, ∑ j ∈ range s, N (X.shift (-grid i j)) := by
  simpa [N,Count] using tile_sum (fun _ _ => (1:ℝ)) (by intros; rfl) s X

theorem mark_as_sum (l q : ℝ) (s : ℕ) (X : Config) :
    G l q s X = ∑ i ∈ range s, ∑ j ∈ range s, obs (h l q) (grid i j) X :=
  tile_sum (b l q) (b_cov l q) s X

theorem norm_G (l q : ℝ) (s : ℕ) (X : Config) : ‖G l q s X‖ ≤ Count s X := by
  apply (norm_sum_le _ _).trans
  simpa [Count] using Finset.sum_le_sum (s:=(tile s).points X) (fun x _ => norm_b l q X x)

theorem normalized_field (l q : ℝ) (s : ℕ) (X : Config) :
    ‖fieldAvg (h l q) s X‖ = ((s:ℝ)^2)⁻¹ * ‖G l q s X‖ := by
  rw [mark_as_sum]
  simp only [fieldAvg,average,← Finset.smul_sum, smul_smul, ←pow_two, inv_pow, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((s:ℝ)^2)⁻¹)]


def defect (l q : ℝ) (s : ℕ) (X : Config) := Count s X - ‖G l q s X‖

theorem defect_nonneg (l q : ℝ) (s : ℕ) (X : Config) : 0 ≤ defect l q s X :=
  sub_nonneg.mpr (norm_G _ _ _ _)

theorem defect_meas (l q : ℝ) (s : ℕ) : Measurable (defect l q s) :=
  (tile s).measurable_card.sub ((tile s).measurable_sum (b_meas l q)).norm

theorem count_mean {P : Measure Config} (ts : TailStationary P)
    (i : Integrable N P) (k : ℕ) :
    Integrable (Count k) P ∧ (∫ X, Count k X ∂P) = k^2*(∫ X, N X ∂P) := by
  simp only [funext (count_as_sum k)]
  have h (a b : ℕ) : Integrable (fun X => N (Config.shift (-grid a b) X)) P :=
    (ts.mp _).integrable_comp_of_integrable i
  have hs (a : ℕ) := integrable_finsetSum (range k) (fun j _ => h a j)
  have eq (a b : ℕ) : ∫ X, N (Config.shift (-grid a b) X) ∂P = ∫ X, N X ∂P := by
    have h := integral_map (μ:=P) (Config.measurable_shift' (-grid a b)).aemeasurable
      meas_N.aestronglyMeasurable
    rw [ts.shift] at h
    exact h.symm
  refine ⟨integrable_finsetSum _ (fun a _ => hs a),?_⟩
  rw [integral_finsetSum _ (fun a _ => hs a)]
  simp only [fun a => integral_finsetSum (range k) (fun j _ => h a j),eq,sum_const,
    card_range,nsmul_eq_mul]
  ring

theorem from_nine_three {P : Measure Config} {l q δ : ℝ}
    (ts : TailStationary P) (ni : Integrable N P)
    (est : ∀ᶠ s : ℕ in atTop, ∫ X, defect l q s X ∂P ≤ δ*s^2) :
    BlockEstimate P l q δ := by
  filter_upwards [est,eventually_gt_atTop 0] with k hk pos
  have ik : 0 < (k:ℝ) := by exact_mod_cast pos
  obtain ⟨int,eq⟩ := count_mean ts ni k
  have ih : Integrable (fun X => ‖G l q k X‖) P :=
    int.mono' ((tile k).measurable_sum (b_meas l q)).norm.aestronglyMeasurable
      (ae_of_all _ fun X => by simpa only [norm_norm] using norm_G l q k X)
  simp only [defect,integral_sub int ih,eq] at hk
  simp_rw [normalized_field]
  rw [integral_const_mul,←div_eq_inv_mul,sub_le_iff_le_add,←sub_le_iff_le_add']
  apply (le_div_iff₀ (by positivity : 0 < (k:ℝ)^2)).mpr
  linarith

end SunHu

