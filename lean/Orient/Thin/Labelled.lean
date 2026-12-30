import Orient.Thin.Switch
import Orient.Thin.Deletion

/-! Smooth representative of the priority factor at fixed rejected sites.
The formula does not choose a continuous branch of the wrapping map. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ContDiff
namespace Orient.Thin
variable {p : Period} {η : ℝ} {k : ℕ}

def keep (η : ℝ) (p : Period) (A : Finset (Fin k)) (y : Plane) (x : Fin k → Plane) :=
  ∏ i ∈ A, edge η p (x i) y

def ordered (η : ℝ) (p : Period) : ℕ → Finset (Fin k) → Sites → (Fin k → Plane) → ℝ
  | 0, _, _, _ => 1
  | n+1, A, Y, x => ((∑ i ∈ A, ordered η p n (A.erase i) Y x) +
      ∑ y ∈ Y, (1-keep η p A y x) * ordered η p n A (Y.erase y) x) / (n+1 : ℝ)

lemma keep_bounds (η : ℝ) (p : Period) (A : Finset (Fin k)) (y : Plane) (x : Fin k → Plane) :
    0 ≤ keep η p A y x ∧ keep η p A y x ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (step_bounds _).1,Finset.prod_le_one₀
    (fun _ _ => (step_bounds _).1) fun _ _ => (step_bounds _).2⟩

lemma keep_eq (η : ℝ) (p : Period) (A : Finset (Fin k)) (y : Plane) {x : Fin k → Plane}
    (hi : Function.Injective (p.fold ∘ x)) :
    accept η p (A.image (p.fold ∘ x)) y = keep η p A y x := by
  rw [accept,Finset.prod_image hi.injOn]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [edge_symm]
  change step01 ((d p (p.fold (x i)) y-η)/η) = _
  rw [d_fold]
  rfl

lemma ordered_eq (η : ℝ) (p : Period) (n : ℕ) (A : Finset (Fin k)) (Y : Sites)
    {x : Fin k → Plane} (hi : Function.Injective (p.fold ∘ x)) :
    reject η p n (A.image (p.fold ∘ x)) Y = ordered η p n A Y x := by
  induction n generalizing A Y with
  | zero => rfl
  | succ n ih =>
    rw [reject,ordered,Finset.sum_image hi.injOn]
    simp only [← Finset.image_erase hi,keep_eq η p _ _ hi,ih]

lemma keep_smooth (hη : 0 < η) (hp : 4*η < p.L) (A : Finset (Fin k)) (y : Plane) :
    ContDiff ℝ ∞ (keep η p A y) := by
  unfold keep
  refine contDiff_prod (f := fun i (x : Fin k → Plane) => edge η p (x i) y) fun i _ => ?_
  simp_rw [edge_sub]
  have h : ContDiff ℝ ∞ (fun x : Fin k → Plane => x i-y) :=
    (contDiff_apply ℝ Plane i).sub contDiff_const
  exact (periodicEdge_smooth hη hp).comp h

theorem ordered_smooth (hη : 0 < η) (hp : 4*η < p.L) (n : ℕ)
    (A : Finset (Fin k)) (Y : Sites) : ContDiff ℝ ∞ (ordered η p n A Y) := by
  induction n generalizing A Y with
  | zero => exact contDiff_const
  | succ n ih =>
    rw [show ordered η p (n+1) A Y = fun x => ((∑ i ∈ A, ordered η p n (A.erase i) Y x) +
        ∑ y ∈ Y, (1-keep η p A y x) * ordered η p n A (Y.erase y) x) / (n+1 : ℝ)
      from funext fun _ => by rw [ordered]]
    apply ContDiff.div_const
    refine ContDiff.add (ContDiff.sum fun i _ => ih (A.erase i) Y)
      (ContDiff.sum fun y _ => ?_)
    exact (contDiff_const.sub (keep_smooth hη hp A y)).mul (ih A (Y.erase y))

def labelled (p : Period) (x : Fin k → Plane) (A : Finset (Fin k)) : Config :=
  conf (A.image (p.fold ∘ x))

lemma sector_points (p : Period) (x : Fin k → Plane) (A : Finset (Fin k)) (σ : Fin k → Bits) :
    points (A.image fun i => (rep (some p) (x i),σ i)) = labelled p x A := by
  apply Config.ext'
  simp [points,labelled,conf,image_image,rep,wrap_fold,Function.comp_def]

lemma labelled_sites (p : Period) (x : Fin k → Plane) (A : Finset (Fin k)) :
    sites p (labelled p x A) = A.image (p.fold ∘ x) := by
  ext y
  rw [mem_sites]
  change (y ∈ A.image (p.fold ∘ x) ∧ y ∈ p.domain) ↔ _
  refine and_iff_left_of_imp ?_
  intro hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact p.fold_mem _

lemma separated_nearby (hη : 0 < η) {x : Fin k → Plane}
    (hx : ∀ i j, i ≠ j → η < d p (x i) (x j)) :
    ∀ᶠ z in 𝓝 x, Function.Injective (p.fold ∘ z) := by
  have h : ∀ᶠ z in 𝓝 x, ∀ i j : Fin k, i ≠ j → η < d p (z i) (z j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · simp [e]
    have hc : Continuous fun z : Fin k → Plane => ‖(x i - x j) - (z i - z j)‖ :=
      (continuous_const.sub ((continuous_apply i).sub (continuous_apply j))).norm
    have h0 : ‖(x i - x j) - (x i - x j)‖ < d p (x i) (x j) - η := by
      rw [sub_self,norm_zero]
      exact sub_pos.mpr (hx i j e)
    have he : ∀ᶠ z in 𝓝 x, ‖(x i - x j) - (z i - z j)‖ < d p (x i) (x j) - η :=
      hc.continuousAt (gt_mem_nhds h0)
    filter_upwards [he] with z hz _
    linarith [d_bound p (x i) (x j) (z i) (z j)]
  filter_upwards [h] with z hz i j he
  by_contra hne
  have h1 := hz i j hne
  rw [← d_fold p (z i),d_symm,← d_fold p (z j)] at h1
  change p.fold (z i) = p.fold (z j) at he
  rw [he] at h1
  have h2 := d_le p (p.fold (z j)) (p.fold (z j)) 0
  rw [sub_self,p.shift_zero,add_zero,norm_zero] at h2
  linarith

theorem score_smooth (hη : 0 < η) (hp : 4*η < p.L) {x : Fin k → Plane}
    (hx : ∀ i j, i ≠ j → η < d p (x i) (x j)) (A : Finset (Fin k)) (T : Config) :
    ContDiffAt ℝ ∞ (fun z => score η p (labelled p z A) T) x := by
  refine (ordered_smooth hη hp (A.card + (sites p T).card) A (sites p T)).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [separated_nearby hη hx] with z hz
  rw [score,labelled_sites,Finset.card_image_of_injective _ hz,ordered_eq η p _ _ _ hz]

end Orient.Thin
