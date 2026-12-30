import Order.PairJets

noncomputable section
open LJ Filter Topology Finset
open scoped Classical ContDiff
namespace Orient.Evo.Gas
open Thin

variable {k : ℕ} {f : Plane → ℝ}

def cell (f : Plane → ℝ) (i j : Fin k) : SectorFn k :=
  fun x A => if i ∈ A ∧ j ∈ A then f (x i-x j) else 0

def total (f : Plane → ℝ) : SectorFn k :=
  fun x A => (∑ i, ∑ j, cell f i j x A) / 2

lemma total_eq (f : Plane → ℝ) (x : Args k) (A : Finset (Fin k)) :
    total f x A = (1/2:ℝ) * ∑ i ∈ A, ∑ j ∈ A, f (x i-x j) := by
  rw [total,one_div,← div_eq_inv_mul]
  congr 1
  rw [← sum_subset (subset_univ A) (f := fun i => ∑ j, cell f i j x A)
    (fun i _ hi => by simp [cell,hi])]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_subset (subset_univ A) (f := fun j => cell f i j x A)
    (fun j _ hj => by simp [cell,hj])]
  exact sum_congr rfl fun j hj => by simp [cell,hi,hj]

lemma total_sub (f g : Plane → ℝ) :
    total (k := k) (f-g) = fun x A => total f x A - total g x A := by
  funext x A
  simp only [total_eq,Pi.sub_apply,sum_sub_distrib,mul_sub]

private lemma smooth_cell (hf : ContDiff ℝ ∞ f) (i j : Fin k) (A) :
    ContDiff ℝ ∞ (fun x => cell f i j x A) := by
  unfold cell
  by_cases h : i ∈ A ∧ j ∈ A
  · simp only [ite_eq_left h]
    exact hf.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Args k => x i-x j))
  simp only [ite_eq_right h]
  exact contDiff_const

lemma smooth_total (hf : ContDiff ℝ ∞ f) (A : Finset (Fin k)) :
    ContDiff ℝ ∞ (fun x => total f x A) :=
  (ContDiff.sum fun i _ => ContDiff.sum fun j _ => smooth_cell hf i j A).div_const _

private lemma mixed_sum {ι : Type} [Fintype ι] (F : ι → SectorFn k)
    (h : ∀ i A, ContDiff ℝ ∞ (fun x => F i x A))
    (l : List (Op k)) (x : Args k) (A) :
    mixed l (fun z B => ∑ i, F i z B) x A = ∑ i, mixed l (F i) x A := by
  induction l generalizing x A with
  | nil => rfl
  | cons o l ih =>
    rcases o with ⟨a,_|d⟩
    · simp only [mixed,ih,sum_sub_distrib]
    simp only [mixed_dir,ih]
    refine deriv_fun_sum (A := fun i t => mixed l (F i) (x+t • dir a d) A) fun i _ => ?_
    have sm : SmoothOn (1+l.length) Set.univ (F i) :=
      fun B => ((h i B).of_le (by simp)).contDiffOn
    exact (line_zero (((sm.mixed isOpen_univ l (m := 1) le_rfl A).differentiableOn
      (by simp)).differentiableAt (by simp : Set.univ ∈ 𝓝 x)) _).differentiableAt

lemma mixed_total (hf : ContDiff ℝ ∞ f) (l : List (Op k)) (x : Args k) (A) :
    mixed l (total f) x A = (∑ i, ∑ j, mixed l (cell f i j) x A) / 2 := by
  unfold total
  rw [mixed_div (fun z B => ∑ i, ∑ j, cell f i j z B),
    mixed_sum (fun i z B => ∑ j, cell f i j z B)
      (fun i B => ContDiff.sum fun j _ => smooth_cell hf i j B)]
  exact congrArg (· / (2:ℝ)) (sum_congr rfl fun i _ =>
    mixed_sum (cell f i) (smooth_cell hf i) l x A)

private lemma cell_dir (hf : ContDiff ℝ ∞ f) (i j a : Fin k) (d : Fin 2)
    (x : Args k) (A) :
    deriv (fun t : ℝ => cell f i j (x+t • dir a d) A) 0 =
      cell (fun y => fderiv ℝ f y (dir a d i-dir a d j)) i j x A := by
  by_cases h : i ∈ A ∧ j ∈ A
  · let v := dir a d i-dir a d j
    have e (t : ℝ) : (x+t • dir a d) i-(x+t • dir a d) j = x i-x j+t • v := by
      simp only [Pi.add_apply,Pi.smul_apply,v,smul_sub]; abel
    simp only [cell,ite_eq_left h,e]
    have hd : HasDerivAt (fun t : ℝ => x i-x j+t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (x i-x j)
    have dg := (hf.differentiable (by simp) (x i-x j+(0:ℝ) • v)).hasFDerivAt
    simpa only [Function.comp_def,zero_smul,add_zero] using (dg.comp_hasDerivAt 0 hd).deriv
  simp [cell,h]

private lemma small_dir (i j a : Fin k) (d : Fin 2) :
    ‖dir a d i-dir a d j‖ ≤ 1 := by
  by_cases hi : i = a <;> by_cases hj : j = a <;>
    simp [dir,hi,hj]

-- A mixed operation on an ordered pair is still a function of one
-- displacement. Only differentiation consumes an order of the jet.
private lemma cell_jet (hf : ContDiff ℝ ∞ f) (i j : Fin k) (l : List (Op k)) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ mixed l (cell f i j) = cell g i j ∧
      (∀ m : ℕ, ∀ z, ∃ n ≤ m+l.length,
        ‖iteratedFDeriv ℝ m g z‖ ≤ ‖iteratedFDeriv ℝ n f z‖) ∧
      (∀ o ∈ l, o.1 ≠ i → o.1 ≠ j → g = 0) := by
  induction l with
  | nil => exact ⟨f,hf,rfl,fun m _ => ⟨m,le_rfl,le_rfl⟩,by simp⟩
  | cons o l ih =>
    obtain ⟨g,hg,e,b,s⟩ := ih
    rcases o with ⟨a,_|d⟩
    · by_cases h : a = i ∨ a = j
      · refine ⟨g,hg,?_,fun m z => ?_,?_⟩
        · funext x A
          rcases h with rfl|rfl <;> simp [mixed,e,cell]
        · obtain ⟨n,hn,u⟩ := b m z
          exact ⟨n,by simp; omega,u⟩
        · intro o ho hi hj
          rcases List.mem_cons.mp ho with rfl|ho
          · exact False.elim (h.elim hi hj)
          exact s o ho hi hj
      push Not at h
      refine ⟨0,contDiff_const,?_,fun m z => ⟨0,Nat.zero_le _,by simp⟩,by simp⟩
      funext x A
      simp [mixed,e,cell,Ne.symm h.1,Ne.symm h.2]
    let v := dir a d i-dir a d j
    have dg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    refine ⟨fun y => fderiv ℝ g y v,dg.clm_apply contDiff_const,?_,?_,?_⟩
    · funext x A
      rw [mixed_dir,e]
      exact cell_dir hg i j a d x A
    · intro m z
      obtain ⟨n,hn,u⟩ := b (m+1) z
      refine ⟨n,by simp; omega,?_⟩
      have h := norm_iteratedFDeriv_clm_apply_const (c := v) (n := m)
        (dg.contDiffAt (x := z)) (by simp)
      rw [norm_iteratedFDeriv_fderiv] at h
      exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) (small_dir i j a d)).trans u)
    · intro o ho hi hj
      rcases List.mem_cons.mp ho with rfl|ho
      · change a ≠ i at hi
        change a ≠ j at hj
        funext z
        simp [v,dir,Function.update_of_ne hi.symm,Function.update_of_ne hj.symm]
      rw [s o ho hi hj]
      funext z
      simp

lemma cell_bound (hf : ContDiff ℝ ∞ f) (i j : Fin k) (l : List (Op k))
    (x : Args k) {B : ℝ} (h : ∀ n ≤ l.length, ‖iteratedFDeriv ℝ n f (x i-x j)‖ ≤ B) :
    |mixed l (cell f i j) x univ| ≤ B := by
  obtain ⟨g,_,e,b,_⟩ := cell_jet hf i j l
  obtain ⟨n,hn,hb⟩ := b 0 (x i-x j)
  rw [zero_add] at hn
  simpa [e,cell] using hb.trans (h _ hn)

lemma cell_support (hf : ContDiff ℝ ∞ f) {i j : Fin k} {l : List (Op k)}
    {x : Args k} (h : mixed l (cell f i j) x univ ≠ 0) (o : Op k) (ho : o ∈ l) :
    o.1 = i ∨ o.1 = j := by
  obtain ⟨g,_,e,_,s⟩ := cell_jet hf i j l
  by_contra! hn
  exact h (by simp [e,s o ho hn.1 hn.2,cell])

lemma mixed_congr {F G : SectorFn k} {x : Args k} (e : F =ᶠ[𝓝 x] G)
    (l : List (Op k)) (A) : mixed l F x A = mixed l G x A := by
  induction l generalizing x A with
  | nil => exact congrFun e.eq_of_nhds A
  | cons o l ih =>
    rcases o with ⟨a,_|d⟩
    · simp only [mixed,ih e]
    rw [mixed_dir,mixed_dir]
    apply Filter.EventuallyEq.deriv_eq
    have t : Tendsto (fun t : ℝ => x+t • dir a d) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x+t • dir a d) by fun_prop).continuousAt
        (x := (0:ℝ)) |>.tendsto
    exact (t.eventually e.eventuallyEq_nhds).mono fun _ h => ih h A

end Orient.Evo.Gas
