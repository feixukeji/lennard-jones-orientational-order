import Order.JetComposition

/-! Absorb the smooth exponential into the logarithmic loss of the product
of the cutoff factors. All exponents are fixed before choosing the period. -/
noncomputable section
open LJ Set Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet

variable {R : ℝ} {X : Cloud} {g h : Fun} {d e D : ℕ}

lemma loss_mono (hr : 1 ≤ R) (hd : d ≤ D) {x y : ℝ} (p : 0 < x) (xy : x ≤ y) :
    loss R d y ≤ loss R D x := by
  have r := zero_le_one.trans hr
  have arg : 1+max 0 (R^d-log y) ≤ 1+max 0 (R^D-log x) :=
    add_le_add_right (max_le_max le_rfl
      (sub_le_sub (pow_le_pow_right₀ hr hd) (log_le_log p xy))) _
  exact mul_le_mul (pow_le_pow_right₀ hr hd)
    ((pow_le_pow_left₀ (by positivity) arg _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (le_max_left _ _)) hd))
    (by positivity) (by positivity)

lemma loss_index (hr : 1 ≤ R) (hd : d ≤ D) (x : ℝ) :
    loss R d x ≤ loss R D x := by
  have r := zero_le_one.trans hr
  have arg : 1+max 0 (R^d-log x) ≤ 1+max 0 (R^D-log x) := by gcongr
  exact mul_le_mul (pow_le_pow_right₀ hr hd)
    ((pow_le_pow_left₀ (by positivity) arg _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (le_max_left _ _)) hd))
    (by positivity) (by positivity)

lemma RelativeCut.raise (hr : 1 ≤ R) (he : d ≤ e) (b : RelativeCut X R d g) :
    RelativeCut X R e g :=
  ⟨b.1,b.2.weaken (mul_le_mul_of_nonneg_right (loss_index hr he _) b.1.1)⟩

lemma RelativeCut.congr (b : RelativeCut X R d g) (eq : g =ᶠ[𝓝 (id : Map)] h) :
    RelativeCut X R d h := by
  unfold RelativeCut
  rw [← eq.eq_of_nhds]
  exact ⟨b.1,b.2.congr eq⟩

lemma TwoCuts.congr (b : TwoCuts X R d g) (eq : g =ᶠ[𝓝 (id : Map)] h) :
    TwoCuts X R d h :=
  ⟨b.1.congr eq,b.2.congr (eq.mono fun _ h => congrArg (1-·) h)⟩

lemma TwoCuts.raise (hr : 1 ≤ R) (he : d ≤ e) (b : TwoCuts X R d g) :
    TwoCuts X R e g := ⟨b.1.raise hr he,b.2.raise hr he⟩

lemma TwoCuts.flip (b : TwoCuts X R d g) : TwoCuts X R d (fun u => 1-g u) :=
  ⟨b.2,by simpa only [sub_sub_cancel] using b.1⟩

lemma fixed_bound (X : Cloud) (y : ℝ) (k : ℕ) : Bound X k (fun _ => y) |y| := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [Bound]
    exact ⟨le_rfl,fun _ _ => .of_forall fun _ => differentiableAt_const _,
      fun o _ => ((zero_bound X k).weaken (abs_nonneg y)).congr
        (.of_forall fun v => by simp [diff])⟩

lemma fixed_cut (X : Cloud) (hr : 1 ≤ R) (d : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    RelativeCut X R d (fun _ => y) := by
  refine ⟨hy,(fixed_bound X y 8).weaken ?_⟩
  rw [abs_of_nonneg hy.1]
  exact le_mul_of_one_le_left hy.1 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr)
    (one_le_pow₀ (le_add_of_nonneg_right (le_max_left _ _))))

lemma fixed_cuts (X : Cloud) (hr : 1 ≤ R) (d : ℕ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    TwoCuts X R d (fun _ => y) :=
  ⟨fixed_cut X hr d hy,fixed_cut X hr d ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩⟩

lemma RelativeCut.mul (hr : 2 ≤ R) (a : RelativeCut X R d g) (b : RelativeCut X R e h) :
    RelativeCut X R (8+d+e) (fun u => g u * h u) := by
  have r : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le r
  have nn := a.1.1
  have mm := b.1.1
  refine ⟨mul_range a.1 b.1,(a.2.mul b.2).weaken ?_⟩
  rcases (mul_nonneg nn mm).eq_or_lt with zero|pos
  · rcases mul_eq_zero.mp zero.symm with z|z <;> simp [z]
  let x := g id*h id
  let H := 1+max 0 (R^(8+d+e) - log x)
  have u : 1 ≤ H := le_add_of_nonneg_right (le_max_left _ _)
  have bd {y : ℝ} {m : ℕ} (l : x ≤ y) (k : m ≤ 8+d+e) :
      loss R m y ≤ R^m * H^m := by
    have v : R^m-log y ≤ R^(8+d+e)-log x :=
      sub_le_sub (pow_le_pow_right₀ r k) (log_le_log pos l)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (max_le_max le_rfl v) 1) _) (by positivity)
  have n : 0 ≤ loss R d (g id) := by unfold loss; positivity
  have m : 0 ≤ loss R e (h id) := by unfold loss; positivity
  have uu := zero_le_one.trans u
  calc
    _ ≤ R^8 * (R^d * H^d * g id * (R^e * H^e * h id)) := by
      have t := bd (m := d) (mul_le_of_le_one_right nn b.1.2) (by omega)
      have s := bd (m := e) (mul_le_of_le_one_left mm a.1.2) (by omega)
      gcongr
    _ = R^(8+d+e) * H^(d+e) * x := by simp only [pow_add,x]; ring
    _ ≤ R^(8+d+e) * H^(8+d+e) * x := by
      have xx : 0 < x := pos
      gcongr
      omega

theorem exponential_product (d e : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ (X : Cloud) (g h : Fun), RelativeCut X R d g → Bound X 8 h (R^e) →
      let f := fun u => g u * exp (h u)
      Bound X 8 f (loss R D |f id| * |f id|) := by
  obtain ⟨m,he⟩ := exp_jets e
  let D := 8+d+m+e+1
  refine ⟨D,?_⟩
  filter_upwards [he,eventually_ge_atTop (2:ℝ)] with R ex hr
  intro X g h cut b f
  have r : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le r
  have n := cut.1.1
  have val : |f id| = g id*exp (h id) := abs_of_nonneg (mul_nonneg n (exp_pos _).le)
  refine (cut.2.mul (ex X h b)).weaken ?_
  rw [val]
  rcases n.eq_or_lt with z|pos
  · simp [← z]
  have l : R^d-log (g id) ≤ R^D-log (g id*exp (h id)) := by
    rw [log_mul pos.ne' (exp_pos _).ne',log_exp]
    unfold D
    rw [pow_succ _ (8+d+m+e)]
    linarith only [b.value,le_abs_self (h id),pow_le_pow_right₀ r (by omega : e ≤ 8+d+m+e),
      pow_le_pow_right₀ r (by omega : d ≤ 8+d+m+e),
      mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ R^(8+d+m+e))]
  rw [loss,loss]
  calc
    _ = 2^8 * R^d * R^m * (1+max 0 (R^d-log (g id)))^d * (g id * exp (h id)) := by ring
    _ ≤ R^D * (1+max 0 (R^D-log (g id*exp (h id))))^D * (g id * exp (h id)) := by
      have coeff : 2^8 * R^d * R^m ≤ R^D :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) hr _) (by positivity)) (by positivity)).trans (by
            rw [← pow_add,← pow_add]; exact pow_le_pow_right₀ r (by unfold D; omega))
      have arg := add_le_add_right (max_le_max (le_refl (0:ℝ)) l) 1
      exact mul_le_mul_of_nonneg_right (mul_le_mul coeff
        ((pow_le_pow_left₀ (by positivity) arg d).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right (le_max_left _ _)) (by unfold D; omega)))
        (by positivity) (by positivity)) (by positivity)

end Orient.Swap.Jet
