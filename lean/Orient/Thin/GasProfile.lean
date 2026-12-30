import Orient.Thin.MomentInt
import Orient.Thin.Generating

/-! Sector weights and the coefficients of the original periodic
partition function. -/
noncomputable section
open MeasureTheory Finset Filter LJ LJ.Local LJ.Exp
open scoped Classical ENNReal BigOperators
namespace Orient.Thin.Cluster
variable {ι : Type*} [DecidableEq ι] {w : Window} {p : Period} {η β μ : ℝ}
  {k : ℕ} {x : Args k} {A : Finset (Fin k)}

lemma Stable.bounded {H : Finset ι → ℝ} {g : ι → ι → ℝ} {c : ℝ} {T : Finset ι}
    (h : Stable T H g c) (S : Finset ι) (hs : S ⊆ T) : |H S| ≤ c^S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|he
    · simp [h.empty]
    obtain ⟨a,ha,w,hw,h1⟩ := h.remove S hs he
    have e := h1 ∅ (empty_subset _) (by simp)
    simp only [union_empty,prod_empty,mul_one] at e
    rw [e,abs_mul,← card_erase_add_one ha,pow_succ']
    exact mul_le_mul hw (ih _ (erase_ssubset ha) ((erase_subset _ _).trans hs))
      (abs_nonneg _) h.nonneg

def density (w : Window) (β μ η : ℝ) (p : Period) (x : Args k)
    (A : Finset (Fin k)) (Y : Sites) :=
  p.weight w.m w.n β μ (conf Y) * kernel w β η p A x (conf Y)

omit [DecidableEq ι] in
lemma product_avg_bound {κ α : Type*} [Fintype κ] [Fintype α] [Nonempty α]
    {F : ι → (κ → α) → ℝ} {c : ℝ} (hf : ∀ i t, |F i t| ≤ c) (T : Finset ι) :
    |𝔼 t, ∏ i ∈ T, F i t| ≤ c^T.card := by
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun t _ => ?_)
  rw [Finset.abs_prod,← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hf i t

lemma weights_le_one [Fintype ι] (hs : Suitable w η) (hp : 4 < p.L)
    (hb : 1 ≤ β) (hm : μ ≤ w.hi) (hx : x ∈ sectorSet η p k) (A : Finset (Fin k))
    {y : ι → Plane} (hi : Function.Injective y) (hy : ∀ i, y i ∈ p.domain) (T : Finset ι) :
    weights w β μ η p x A y T ≤ 1 := by
  obtain ⟨hη,_,B,D,h,hs⟩ := hs
  refine le_of_tendsto (approx_limit w β μ η A (separated_nearby hη hx).self_of_nhds hi hy T)
    (Eventually.of_forall fun n => ?_)
  rw [approx,moment_apply]
  have hβ : 0 ≤ β := by linarith
  have h1 := (gas_stable h.stable hp hβ hm hi hy T).bounded T (Subset.refl _)
  have h2 := activity_bound (α := Fin (n+1)) hs hη hp hβ hx A hy
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul h1 (product_avg_bound h2 T) (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_pow,← Real.exp_add]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [h.hD]))

theorem profile (hs : Suitable w η) (hp : 4 < p.L)
    (hb : 1 ≤ β) (hm : μ ≤ w.hi) (hx : x ∈ sectorSet η p k) (A : Finset (Fin k)) :
    Profile p (density w β μ η p x A) := by
  refine ⟨?_,fun {n} T => ?_,fun Y hy => ?_⟩
  · have h := weights_empty w β μ η p x A (0 : Fin 0 → Plane)
    rw [weights,gasWeight,Finset.image_empty] at h
    exact h
  · have hcf : Measurable fun y : Fin n → Plane => conf (T.image y) := by
      simp_rw [eval_conf]
      exact (measurable_cf' _).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val)
    exact ((p.measurable_weight (by linarith [w.hn]) w.hm β μ).comp hcf).mul
      ((kernel_meas w hp (by linarith : 0 < β) η A x).comp hcf)
  refine ⟨mul_nonneg (Real.exp_pos _).le (kernel_nonneg _ _ _ _ _ _ _),?_⟩
  have h := weights_le_one hs hp hb hm hx A (y := (Subtype.val : Y → Plane))
    Subtype.val_injective (fun i => hy _ i.2) univ
  rw [weights,gasWeight,show univ.image (Subtype.val : Y → Plane) = Y by ext; simp] at h
  exact h

variable {W : Sites → ℝ}

lemma Profile.bounded_series (h : Profile p W) (j : ℕ) :
    SeriesBound (fun n => massInt p W (n+j)) := by
  let v := (volume p.domain).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
    ((Real.summable_pow_div_factorial (v*2)).mul_right (v^j))
  intro n
  obtain ⟨h1,h2⟩ := h.mass_bound (n+j)
  rw [abs_of_nonneg h1]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ (2:ℝ)^n)) (by positivity)).trans ?_
  unfold v
  rw [mul_pow,pow_add,div_mul_eq_mul_div,mul_right_comm]

lemma Profile.summable (h : Profile p W) :
    Summable (fun n => massInt p W n / n.factorial) := by
  simpa using (h.bounded_series 0).summable one_mem

theorem mass_series (hs : Suitable w η) (hp : 4 < p.L) (hb : 1 ≤ β)
    (hm : μ ≤ w.hi) (hx : x ∈ sectorSet η p k) (A : Finset (Fin k)) :
    (part w β μ η p (labelled p x A)).toReal =
      ∑' n, massInt p (density w β μ η p x A) n / n.factorial := by
  let W := density w β μ η p x A
  have h : Profile p W := profile hs hp hb hm hx A
  have hb' : 0 < β := by linarith
  have hf := p.measurable_weight (by linarith [w.hn] : 2 < w.n) w.hm β μ
  have hg := kernel_meas w hp hb' η A x
  rw [part_eq_integral w hp hb' μ η (separated_nearby hs.1 hx).self_of_nhds,
    Period.raw,lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hg.ennreal_ofReal]
  simp only [Pi.mul_apply]
  rw [lintegral_mQ (F := fun T => ENNReal.ofReal (p.weight w.m w.n β μ T) *
      ENNReal.ofReal (kernel w β η p A x T)) (hf.ennreal_ofReal.mul hg.ennreal_ofReal)]
  have he (n : ℕ) : lI (Fin n) p.domain (fun T => ENNReal.ofReal (p.weight w.m w.n β μ T) *
      ENNReal.ofReal (kernel w β η p A x T)) = ENNReal.ofReal (massInt p W n) := by
    have hn (y : Fin n → Plane) : 0 ≤ fullWeight W y :=
      mul_nonneg (Real.exp_pos _).le (kernel_nonneg _ _ _ _ _ _ _)
    rw [massInt,ofReal_integral_eq_lintegral_ofReal (f := fullWeight W) (h.nice univ).integrable
      (Eventually.of_forall hn),product_eq]
    refine lintegral_congr fun y => ?_
    have e : conf (univ.image y) = cf y := by
      apply Config.ext'; ext z; simp [conf,cf]
    rw [fullWeight,evalSet]
    unfold W density
    rw [e]
    exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  simp only [he]
  rw [ENNReal.tsum_toReal_eq (fun n => ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast n.factorial_ne_zero)) ENNReal.ofReal_ne_top)]
  refine tsum_congr fun n => ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (h.mass_bound n).1,div_eq_inv_mul]

end Orient.Thin.Cluster
