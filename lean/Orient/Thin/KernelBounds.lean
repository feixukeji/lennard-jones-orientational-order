import Orient.Thin.Interaction

/-! Majorants for differentiation at fixed period. The activity can be
increased by any finite factor, by `Period.raw_finite`. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ENNReal ContDiff
namespace Orient.Thin

variable {p : Period} {β η : ℝ} {k : ℕ}

lemma pair_jet (w : Window) (hp : 4 < p.L) (hb : 0 < β) (r : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ {k : ℕ} (i : Fin k) (y : Plane) (x : Fin k → Plane),
      Jet r 1 (fun z => Real.exp (-b) * pair w.m w.n β p (z i - y)) x := by
  choose C hC h using pair_bound hp w.hn w.hm hb
  let b := ∑ j ∈ Finset.range (r+1), C j
  have h0 : 0 < b := Finset.sum_pos (fun _ _ => hC _) (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨b,h0,fun {k} i y x => ?_⟩
  let f := fun z => pair w.m w.n β p (z-y)
  have hf : ContDiff ℝ ∞ f := (pair_smooth hp w.hn w.hm hb).comp (contDiff_id.sub contDiff_const)
  let π : (Fin k → Plane) →L[ℝ] Plane := ContinuousLinearMap.proj i
  have hπ : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]; exact norm_le_pi_norm z i
  have hd : ContDiff ℝ ∞ (f ∘ π) := hf.comp π.contDiff
  refine ⟨contDiff_const.mul hd,fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (Real.exp (-b) • (f ∘ π)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hd.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg,one_pow,
    inv_mul_le_iff₀ (Real.exp_pos _),mul_one,π.iteratedFDeriv_comp_right hf _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => hπ))).trans ?_)
  unfold f
  rw [iteratedFDeriv_comp_sub]
  have h1 : C j ≤ b := Finset.single_le_sum (f := C) (fun j _ => (hC j).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact (h j _).trans (h1.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp b)))

def normal (w : Window) (β η b : ℝ) (p : Period) (A : Finset (Fin k)) (T : Config)
    (z : Fin k → Plane) :=
  (∏ i ∈ A, ∏ y ∈ sites p T, Real.exp (-b) * pair w.m w.n β p (z i-y)) *
    ordered η p (A.card + size p T) A (sites p T) z

lemma kernel_eq (w : Window) (β η b : ℝ) (p : Period) (A : Finset (Fin k))
    {x : Fin k → Plane} (hi : Function.Injective (p.fold ∘ x)) (T : Config) :
    kernel w β η p A x T =
      Real.exp (A.card * (size p T * b)) * normal w β η b p A T x := by
  unfold kernel normal factors score
  rw [labelled_sites,Finset.card_image_of_injective _ hi, ordered_eq η p _ _ _ hi]
  simp only [Finset.prod_mul_distrib,Finset.prod_const,← Real.exp_nat_mul,size]
  rw [← mul_assoc (Real.exp _),← mul_assoc (Real.exp _),← Real.exp_add,
    show A.card * ((sites p T).card*b) + A.card * ((sites p T).card * -b) = 0 by ring,
    Real.exp_zero,one_mul]

def sectorSet (η : ℝ) (p : Period) (k : ℕ) :=
  {x : Fin k → Plane | ∀ i j, i ≠ j → η < d p (x i) (x j)}

lemma sector_open (η : ℝ) (p : Period) (k : ℕ) : IsOpen (sectorSet η p k) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases e : i = j
  · simp [e]
  have h1 (i : Fin k) : Continuous fun z : Fin k → Plane => ‖(x i-x j)-(z i-z j)‖ :=
    (continuous_const.sub ((continuous_apply i).sub (continuous_apply j))).norm
  have h0 : ‖(x i-x j)-(x i-x j)‖ < d p (x i) (x j) - η := by simpa using hx i j e
  have he : ∀ᶠ z in 𝓝 x, ‖(x i-x j)-(z i-z j)‖ < d p (x i) (x j) - η :=
    (h1 i).continuousAt (gt_mem_nhds h0)
  filter_upwards [he] with z hz _
  linarith [d_bound p (x i) (x j) (z i) (z j)]

lemma normal_jet (w : Window) (hp : 4 < p.L) (hb : 0 < β) (hη : 0 < η)
    (hη' : 4*η < p.L) (r : ℕ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ {k : ℕ} {x : Fin k → Plane}, x ∈ sectorSet η p k →
      ∀ A T, Jet r (((A.card : ℝ)+C) * size p T) (normal w β η b p (k := k) A T) x := by
  obtain ⟨b,hb',he⟩ := pair_jet w hp hb r
  obtain ⟨C,hC,ho⟩ := ordered_jet hη r
  refine ⟨b,C,hb',hC,fun {k x} hx A T => ?_⟩
  have hf (i : Fin k) : Jet r (1 * (sites p T).card) (fun z =>
      ∏ y ∈ sites p T, Real.exp (-b) * pair w.m w.n β p (z i - y)) x :=
    Jet.product _ zero_le_one (F := fun y (z : Fin k → Plane) =>
      Real.exp (-b) * pair w.m w.n β p (z i-y)) fun y _ => he i y x
  have h1 := Jet.product A (by positivity : 0 ≤ 1 * ((sites p T).card : ℝ))
    (F := fun i (z : Fin k → Plane) => ∏ y ∈ sites p T,
      Real.exp (-b) * pair w.m w.n β p (z i-y)) (fun i _ => hf i)
  have h2 := ho p hη' hx (A.card + size p T) A (sites p T) rfl
  rw [show ((A.card : ℝ)+C) * size p T =
    1 * (sites p T).card * A.card + C * (sites p T).card by unfold size; ring]
  exact h1.mul h2 (by positivity)

lemma kernel_local (w : Window) (β b : ℝ) (hη : 0 < η) {x : Fin k → Plane}
    (hx : x ∈ sectorSet η p k) (A : Finset (Fin k)) (T : Config) :
    (fun z => kernel w β η p A z T) =ᶠ[𝓝 x]
      Real.exp (A.card * (size p T * b)) • normal w β η b p A T := by
  filter_upwards [separated_nearby hη hx] with z hz
  exact kernel_eq _ _ _ _ _ _ hz _

theorem kernel_smooth (w : Window) (hp : 4 < p.L) (hb : 0 < β) (hη : 0 < η)
    (hη' : 4*η < p.L) (A : Finset (Fin k)) (T : Config) :
    ContDiffOn ℝ ∞ (fun z => kernel w β η p A z T) (sectorSet η p k) := by
  obtain ⟨b,C,_,_,h⟩ := normal_jet w hp hb hη hη' 0
  refine (sector_open η p k).contDiffOn_iff.mpr fun x hx => ?_
  have hd := (h hx A T).smooth
  exact (contDiff_const.smul hd).contDiffAt.congr_of_eventuallyEq (kernel_local w β b hη hx A T)

theorem kernel_bound (w : Window) (hp : 4 < p.L) (hb : 0 < β) (hη : 0 < η)
    (hη' : 4*η < p.L) (A : Finset (Fin k)) (r : ℕ) :
    ∃ a : ℝ, ∀ T x, x ∈ sectorSet η p k →
      ‖iteratedFDeriv ℝ r (fun z => kernel w β η p A z T) x‖ ≤ Real.exp (a * size p T) := by
  obtain ⟨b,C,_,hC,h⟩ := normal_jet w hp hb hη hη' r
  refine ⟨A.card*b+r*(A.card+C),fun T x hx => ?_⟩
  have h1 := h hx A T
  rw [((kernel_local w β b hη hx A T).iteratedFDeriv ℝ r).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (h1.smooth.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2 : ((A.card : ℝ)+C) * size p T ≤ Real.exp ((A.card+C)*size p T) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_left ((h1.bound r le_rfl).trans
    (pow_le_pow_left₀ (by positivity) h2 r)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

end Orient.Thin
