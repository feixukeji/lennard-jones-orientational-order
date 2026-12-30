import Orient.Thin.RootBound

/-! Single-site activities and their finite-rank approximation. -/
noncomputable section
open Finset Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical BigOperators
namespace Orient.Thin.Cluster
variable {ι α : Type*} [LinearOrder α] {p : Period} {w : Window} {k : ℕ}
  {η β μ M : ℝ} {x : Args k} {z : Plane} {A : Finset (Fin k)}

def StrongField (w : Window) (η M : ℝ) :=
  ∀ {p : Period}, 4 < p.L → ∀ {X : Sites}, OnTorus p X → hard η p X ≠ 0 →
    ∀ z ∈ p.domain, z ∉ X → (∃ a ∈ X, d p z a < 2*η) →
      M ≤ wx w.m w.n (p.lift (conf X)) z

lemma strong_field (w : Window) (M : ℝ) : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1/2 ∧
    ∀ {η}, 0 < η → η ≤ η₀ → StrongField w η M := by
  let w' := {w with hi := max w.hi M,hi_ge := w.hi_ge.trans (le_max_left _ _)}
  obtain ⟨t,ht,ht',hr⟩ := repulsion w'
  refine ⟨min t (1/2),by positivity,min_le_right _ _,fun {η} hη he {p} hp {X} hX hh z hz hn => ?_⟩
  rintro ⟨a,ha,hd⟩
  obtain ⟨v,hv⟩ := exists_lt_of_ciInf_lt (f := fun v => ‖z-a+p.shift v‖) hd
  have h1 : a+p.shift (-v) ∈ (p.lift (conf X)).val := by
    rw [p.mem_lift,p.fold_add,p.fold_id (hX a ha)]; exact ha
  have h2 : z ≠ a+p.shift (-v) := by
    intro e
    have he' := congrArg p.fold e
    rw [p.fold_id hz,p.fold_add,p.fold_id (hX _ ha)] at he'
    exact hn (he'.symm ▸ ha)
  have h3 : dist z (a+p.shift (-v)) < 2*η := by
    rw [dist_eq_norm,p.shift_neg,show z-(a + -p.shift v)=z-a+p.shift v by abel]
    exact hv
  have htη := (le_min_iff.mp he).1
  have hs := lift_spaced (by linarith : η ≤ p.L) (conf X) fun x hx y hy hne =>
    (hard_sep hη hh x hx.1 y hy.1 hne).le
  have h4 := hr hη htη hs h1 (dist_pos.mpr h2) h3
  exact (le_max_right w.hi M).trans ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans h4)

def external (w : Window) (β : ℝ) (p : Period) (x : Args k) (A : Finset (Fin k)) (z : Plane) :=
  ∏ i ∈ A, pair w.m w.n β p (x i-z)

def activity (w : Window) (β η : ℝ) (p : Period) (x : Args k) (A : Finset (Fin k))
    (y : ι → Plane) (i : ι) (t : Fin k ⊕ ι → α) :=
  external w β p x A (y i) * rejectAt η p x y A i t

lemma external_eq (w : Window) (β : ℝ) (hp : 4 < p.L)
    (hi : Function.Injective (p.fold ∘ x)) (hz : z ∈ p.domain)
    (hn : z ∉ A.image (p.fold ∘ x)) :
    external w β p x A z = Real.exp (-β * wx w.m w.n (p.lift (labelled p x A)) z) := by
  have h1 : OnTorus p {z} := by simpa [OnTorus] using hz
  have hd : Disjoint (p.central (conf {z})) (p.central (labelled p x A)) := by
    rw [h1.central]
    exact Set.disjoint_left.mpr fun a ha ha' => hn (Finset.mem_singleton.mp ha ▸ ha'.1)
  have h2 := factors_eq hp (by linarith [w.hn]) w.hm β hi hd
  rw [p.interaction_comm hp (by linarith [w.hn]) w.hm,Period.interaction,central_sum,
    sites_conf h1,sum_singleton] at h2
  simpa only [factors,sites_conf h1,prod_singleton,external] using h2

lemma external_collision (w : Window) (β : ℝ) (hz : z ∈ A.image (p.fold ∘ x)) :
    external w β p x A z = 0 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  refine prod_eq_zero hj (ite_eq_left ⟨-(p.index (x j)),?_⟩)
  rw [Function.comp_apply,Period.fold,p.shift_neg]
  abel

lemma activity_reads (w : Window) (β : ℝ) (hη : 0 < η)
    (p : Period) (x : Args k) (A : Finset (Fin k)) (y : ι → Plane) (i : ι) :
    Reads (support η p x y i) (activity (α := α) w β η p x A y i) :=
  fun _ _ he => congrArg (external w β p x A (y i) * ·) (rank_reads hη p x y A i _ _ he)

lemma activity_bound (h : StrongField w η M) (hη : 0 < η) (hp : 4 < p.L) (hb : 0 ≤ β)
    (hx : x ∈ sectorSet η p k) (A : Finset (Fin k)) {y : ι → Plane}
    (hy : ∀ i, y i ∈ p.domain) (i : ι) (t : Fin k ⊕ ι → α) :
    |activity w β η p x A y i t| ≤ Real.exp (-M*β) := by
  let X := A.image (p.fold ∘ x)
  have hX : OnTorus p X := (labels_dom p x).mono (image_subset_image (subset_univ _))
  rw [activity]
  by_cases he : y i ∈ X
  · rw [external_collision w β he,zero_mul,abs_zero]; positivity
  by_cases hn : ∃ a ∈ X, d p (y i) a < 2*η
  · have h1 := h hp hX (hard_labels hη hx A) _ (hy i) he hn
    rw [external_eq w β hp (separated_nearby hη hx).self_of_nhds (hy i) he,abs_mul,
      abs_of_pos (Real.exp_pos _),abs_of_nonneg (rank_bounds _ _ _ _ _ _ _).1]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (rank_bounds _ _ _ _ _ _ _).2).trans
      (Real.exp_le_exp.mpr ?_)
    change M ≤ wx _ _ (p.lift (labelled p x A)) _ at h1
    linarith [mul_le_mul_of_nonneg_left h1 hb]
  push Not at hn
  have h0 : rejectAt η p x y A i t = 0 := by
    rw [rejectAt,prod_eq_one,sub_self]
    intro j hj
    have hd := hn _ (mem_image_of_mem (p.fold ∘ x) hj)
    rw [Function.comp_apply,d_symm,d_fold] at hd
    simp [edge_far hη hd]
  rw [h0,mul_zero,abs_zero]; positivity

variable [Fintype ι] [DecidableEq ι] {y : ι → Plane}

def weights (w : Window) (β μ η : ℝ) (p : Period) (x : Args k) (A : Finset (Fin k))
    (y : ι → Plane) (T : Finset ι) :=
  gasWeight w β μ p y T * kernel w β η p A x (conf (T.image y))

def approx (w : Window) (β μ η : ℝ) (p : Period) (x : Args k) (A : Finset (Fin k))
    (y : ι → Plane) (n : ℕ) :=
  moment (gasWeight w β μ p y) (activity (α := Fin (n+1)) w β η p x A y)

private lemma same_avg {δ : Type*} {I J : Fintype δ} (f : δ → ℝ) :
    (@univ δ I).expect f = (@univ δ J).expect f := by rw [Subsingleton.elim I J]

lemma approx_limit (w : Window) (β μ η : ℝ) (A : Finset (Fin k))
    (hx : Function.Injective (p.fold ∘ x)) (hi : Function.Injective y)
    (hy : ∀ i, y i ∈ p.domain) (T : Finset ι) :
    Tendsto (fun n => approx w β μ η p x A y n T) atTop (𝓝 (weights w β μ η p x A y T)) := by
  have hD : OnTorus p (T.image y) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hy i
  have hf : factors w.m w.n β p A (conf (T.image y)) x =
      ∏ i ∈ T, external w β p x A (y i) := by
    simp only [factors,sites_conf hD,prod_image hi.injOn,external]
    rw [Finset.prod_comm]
  simp only [weights,kernel,hf,score,sites_conf hD,labelled_sites,
    card_image_of_injective _ hx,card_image_of_injective _ hi,ordered_eq η p _ _ _ hx]
  simp only [approx,moment_apply,activity,prod_mul_distrib,← mul_expect]
  refine (((rank_limit η p x y hi A T).const_mul (∏ i ∈ T, external w β p x A (y i))).const_mul
    (gasWeight w β μ p y T)).congr' (Eventually.of_forall fun n => ?_)
  exact congrArg (gasWeight w β μ p y T * ·) (congrArg ((∏ i ∈ T, external w β p x A (y i)) * ·)
    (same_avg (rankProduct (α := Fin (n+1)) η p x y A T)))

end Orient.Thin.Cluster
