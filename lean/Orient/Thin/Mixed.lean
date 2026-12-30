import Orient.Thin.First

/-! Operations on smooth sectors. A finite-difference test for a mixed
operation can be transferred through pointwise limits by the mean value
theorem, without assuming convergence of the higher derivatives. -/
noncomputable section
open Set Filter Topology LJ
open scoped ContDiff
namespace Orient.Thin

abbrev Args (k : ℕ) := Fin k → Plane
abbrev SectorFn (k : ℕ) := Args k → Finset (Fin k) → ℝ
variable {k : ℕ} {s : Set (Args k)} {f g : SectorFn k} {n : ℕ} {x : Args k}

def SmoothOn (n : ℕ) (s : Set (Args k)) (f : SectorFn k) : Prop :=
  ∀ A, ContDiffOn ℝ n (fun z => f z A) s

def dir (i : Fin k) (j : Fin 2) : Args k :=
  Function.update 0 i (EuclideanSpace.single j 1)

lemma move_eq (x : Args k) (i : Fin k) (j : Fin 2) (t : ℝ) :
    move x i (EuclideanSpace.single j 1) t = x + t • dir i j := by
  ext1 a
  by_cases h : a = i
  · simp [move,dir,h]
  · simp [move,dir,Function.update_of_ne h]

lemma mixed_dir (i : Fin k) (j : Fin 2) (l : List (Op k)) (f : SectorFn k)
    (x : Args k) (A) : mixed ((i,some j)::l) f x A =
      deriv (fun t : ℝ => mixed l f (x + t • dir i j) A) 0 := by
  change deriv (fun t => mixed l f (move x i (EuclideanSpace.single j 1) t) A) 0 = _
  simp_rw [move_eq]

lemma line_deriv {F : Args k → ℝ} {v : Args k} {t : ℝ}
    (h : DifferentiableAt ℝ F (x+t • v)) :
    HasDerivAt (fun u : ℝ => F (x+u • v)) (fderiv ℝ F (x+t • v) v) t := by
  have h1 : HasDerivAt (fun u : ℝ => x+u • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt t h1

lemma line_zero {F : Args k → ℝ} (h : DifferentiableAt ℝ F x) (v : Args k) :
    HasDerivAt (fun u : ℝ => F (x+u • v)) (fderiv ℝ F x v) 0 := by
  have h1 : DifferentiableAt ℝ F (x+(0 : ℝ) • v) := by simpa
  simpa only [zero_smul,add_zero] using line_deriv h1

lemma SmoothOn.lower (h : SmoothOn n s f) {m : ℕ} (he : m ≤ n) : SmoothOn m s f :=
  fun A => (h A).of_le (by exact_mod_cast he)

lemma SmoothOn.mixed (hs : IsOpen s) (h : SmoothOn n s f) (l : List (Op k)) {m : ℕ}
    (hl : m + l.length ≤ n) : SmoothOn m s (Orient.mixed l f) := by
  induction l generalizing m with
  | nil => exact h.lower (by simpa using hl)
  | cons o l ih =>
    rw [List.length_cons] at hl
    have hm := ih (m := m+1) (by omega)
    intro A
    rcases o with ⟨i,_|j⟩
    · have he := hm.lower (Nat.le_succ m)
      exact (he A).sub (he (A.erase i))
    have hd : ContDiffOn ℝ m (fderiv ℝ (fun z => Orient.mixed l f z A)) s :=
      (hm A).fderiv_of_isOpen hs (by simp)
    refine (hd.clm_apply (contDiffOn_const (c := dir i j))).congr fun x hx => ?_
    rw [mixed_dir]
    exact (line_zero (((hm A).differentiableOn (by simp)).differentiableAt
      (hs.mem_nhds hx)) _).deriv

lemma mixed_sub (hs : IsOpen s) (hf : SmoothOn n s f) (hg : SmoothOn n s g)
    (l : List (Op k)) (hl : l.length ≤ n) (hx : x ∈ s) (A) :
    mixed l (fun z B => f z B - g z B) x A = mixed l f x A - mixed l g x A := by
  induction l generalizing x A with
  | nil => rfl
  | cons o l ih =>
    rw [List.length_cons] at hl
    rcases o with ⟨i,_|j⟩
    · simp only [mixed,ih (by omega) hx]; ring
    simp only [mixed_dir]
    let v := dir i j
    have hc : Continuous fun t : ℝ => x+t • v := by fun_prop
    have h0 : x+(0 : ℝ) • v ∈ s := by simpa
    have e : (fun t : ℝ => mixed l (fun z B => f z B - g z B) (x+t • v) A) =ᶠ[𝓝 0]
        fun t => mixed l f (x+t • v) A - mixed l g (x+t • v) A :=
      (hc.continuousAt.eventually (hs.eventually_mem h0)).mono fun _ ht => ih (by omega) ht A
    have hd {F : SectorFn k} (h : SmoothOn n s F) :
        DifferentiableAt ℝ (fun t : ℝ => mixed l F (x+t • v) A) 0 :=
      (line_zero ((((h.mixed hs l (m := 1) (by omega)) A).differentiableOn
        (by simp)).differentiableAt (hs.mem_nhds hx)) v).differentiableAt
    exact e.deriv_eq.trans (deriv_fun_sub (hd hf) (hd hg))

lemma mixed_div (f : SectorFn k) (l : List (Op k)) (x : Args k) (A) (t : ℝ) :
    mixed l (fun z B => f z B / t) x A = mixed l f x A / t := by
  induction l generalizing x A with
  | nil => rfl
  | cons o l ih =>
    rcases o with ⟨i,_|j⟩
    · simp only [mixed,ih,sub_div]
    simp only [mixed_dir,ih,deriv_div_const]

lemma mixed_shift (f : SectorFn k) (l : List (Op k)) (x a : Args k) (A) :
    mixed l (fun z B => f (z+a) B) x A = mixed l f (x+a) A := by
  induction l generalizing x A with
  | nil => rfl
  | cons o l ih =>
    rcases o with ⟨i,_|j⟩
    · simp only [mixed,ih]
    simp only [mixed_dir,ih,add_right_comm x _ a]

lemma mixed_erase (f : SectorFn k) (l : List (Op k)) (x : Args k) (A) (i : Fin k) :
    mixed l (fun z B => f z (B.erase i)) x A = mixed l f x (A.erase i) := by
  induction l generalizing x A with
  | nil => rfl
  | cons o l ih =>
    rcases o with ⟨a,_|j⟩
    · simp only [mixed,ih]; rw [Finset.erase_right_comm]
    simp only [mixed_dir,ih]

def quotient (v : Args k) (t : ℝ) (f : SectorFn k) : SectorFn k :=
  fun z A => (f (z+t • v) A - f z A) / t

lemma mixed_quotient (hs : IsOpen s) (hf : SmoothOn n s f)
    (l : List (Op k)) (hl : l.length ≤ n) (hx : x ∈ s)
    {t : ℝ} {v : Args k} (hx' : x+t • v ∈ s) (A) :
    mixed l (quotient v t f) x A = (mixed l f (x+t • v) A - mixed l f x A) / t := by
  let D := s ∩ (fun y => y+t • v) ⁻¹' s
  have hD : IsOpen D := hs.inter (hs.preimage (continuous_id.add_const _))
  have hF : SmoothOn n D (fun z B => f (z+t • v) B) :=
    fun B => (hf B).comp (contDiffOn_id.add contDiffOn_const) fun _ hy => hy.2
  have hG : SmoothOn n D f := fun B => (hf B).mono inter_subset_left
  unfold quotient
  rw [mixed_div,mixed_sub hD hF hG l hl (show x ∈ D from ⟨hx,hx'⟩),mixed_shift]

end Orient.Thin
