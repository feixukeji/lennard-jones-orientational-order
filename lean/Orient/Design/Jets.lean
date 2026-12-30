import Orient.Flow
import Mathlib.Analysis.Calculus.TaylorIntegral

/-! Local coordinate derivatives on a labelled sector. The bound below is
deliberately unweighted. It is used only for the Taylor error in the limit. -/
noncomputable section
open LJ LJ.Local Filter Topology Set
namespace Orient.Concrete
variable {k n : ℕ}
-- (8.4) labelled sector.
abbrev Sector (k : ℕ) := Fin k → Plane
-- (8.4) a single coordinate line.
def line (x : Sector k) (i : Fin k) (d : Fin 2) (t : ℝ) :=
  Function.update x i (x i+t • EuclideanSpace.single d (1:ℝ))
-- (8.4) the coordinate operation used by mixed.
def part (i : Fin k) (d : Fin 2) (f : Sector k → ℝ) (x : Sector k) :=
  deriv (f ∘ line x i d) 0
-- (8.4) bounds on all coordinate derivatives up to a given order.
def Jets (B : ℝ) (x : Sector k) : ℕ → (Sector k → ℝ) → Prop
  | 0, _ => True
  | l+1, f => ContDiffAt ℝ 1 f x ∧
      ∀ i d, |part i d f x| ≤ B ∧ Jets B x l (part i d f)

variable {B C : ℝ} {x : Sector k} {f g : Sector k → ℝ}
lemma line_eq (x : Sector k) (i : Fin k) (d : Fin 2) (t : ℝ) :
    line x i d t = x+t • (Pi.single i (EuclideanSpace.single d (1:ℝ)) : Sector k) := by
  funext j
  by_cases h : j = i <;> simp [line,h]

@[simp] lemma line_zero (x : Sector k) (i : Fin k) (d : Fin 2) : line x i d 0 = x := by
  simp [line_eq]
lemma line_smooth (x : Sector k) (i : Fin k) (d : Fin 2) :
    Differentiable ℝ (line x i d) := by
  simp only [funext (line_eq x i d)]
  fun_prop
lemma line_deriv (i : Fin k) (d : Fin 2) (t : ℝ) :
    deriv (f ∘ line x i d) t = part i d f (line x i d t) := by
  unfold part
  have e : f ∘ line (line x i d t) i d = fun s => (f ∘ line x i d) (t+s) := by
    funext s
    simp [line_eq,add_smul,add_assoc]
  rw [e,deriv_comp_const_add,add_zero]

lemma part_eq (hf : DifferentiableAt ℝ f x) (i d) :
    part i d f x = fderiv ℝ f x (Pi.single i (EuclideanSpace.single d (1:ℝ))) := by
  let v : Sector k := Pi.single i (EuclideanSpace.single d (1:ℝ))
  have h : DifferentiableAt ℝ f (x+(0:ℝ) • v) := by simpa
  simpa only [part,Function.comp_def,line_eq,zero_smul,add_zero] using h.deriv_comp_add_smul

lemma part_smooth (hf : ContDiffAt ℝ (↑n+1) f x) (i d) :
    ContDiffAt ℝ n (part i d f) x := by
  apply ((hf.fderiv_right le_rfl).clm_apply
    (contDiffAt_const (c := Pi.single i (EuclideanSpace.single d (1:ℝ))))).congr_of_eventuallyEq
  filter_upwards [hf.eventually (by norm_cast; simp)] with y hy
  exact part_eq (hy.differentiableAt (by simp)) _ _

lemma Jets.congr (h : Jets B x n f) (e : g =ᶠ[𝓝 x] f) : Jets B x n g := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    rw [Jets] at h ⊢
    refine ⟨h.1.congr_of_eventuallyEq e,fun i d => ?_⟩
    have u : part i d g =ᶠ[𝓝 x] part i d f := by
      filter_upwards [eventually_eventually_nhds.mpr e] with y hy
      have t : Tendsto (line y i d) (𝓝 0) (𝓝 y) := by
        simpa using (line_smooth y i d).continuous.tendsto 0
      exact ((show g =ᶠ[𝓝 y] f from hy).comp_tendsto t).deriv_eq
    exact ⟨by rw [u.self_of_nhds]; exact (h.2 i d).1,ih (h.2 i d).2 u⟩

lemma Jets.mono {m : ℕ} (h : Jets B x n f) (bc : B ≤ C) (mn : m ≤ n) : Jets C x m f := by
  induction m generalizing n f with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Jets] at h ⊢
      exact ⟨h.1,fun i d => ⟨(h.2 i d).1.trans bc,ih (h.2 i d).2 (by omega)⟩⟩

lemma Jets.sub (h : Jets B x n f) (g' : Jets C x n g) : Jets (B+C) x n (f-g) := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    rw [Jets] at h g' ⊢
    refine ⟨h.1.sub g'.1,fun i d => ?_⟩
    have e : part i d (f-g) =ᶠ[𝓝 x] part i d f - part i d g := by
      filter_upwards [h.1.eventually (by norm_num),g'.1.eventually (by norm_num)] with y a b
      have diff (u : Sector k → ℝ) (r : ContDiffAt ℝ 1 u y) :
          DifferentiableAt ℝ (u ∘ line y i d) 0 := by
        apply DifferentiableAt.comp _ _ (line_smooth _ _ _ _)
        rw [line_zero]
        exact r.differentiableAt one_ne_zero
      exact deriv_sub (diff f a) (diff g b)
    refine ⟨?_, (ih (h.2 i d).2 (g'.2 i d).2).congr e⟩
    rw [e.self_of_nhds,Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (h.2 i d).1 (g'.2 i d).1)

lemma Jets.zero (b : 0 ≤ B) : Jets B x n 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Jets]
    refine ⟨contDiffAt_const,fun i d => ?_⟩
    rw [show part i d (0 : Sector k → ℝ) = 0 by ext; simp [part,Function.comp_def]]
    exact ⟨by simpa,ih⟩

lemma Jets.reindex {m : ℕ} {F : Sector m → ℝ} (e : Fin m → Fin k)
    (he : Function.Injective e) (b : 0 ≤ B) (h : Jets B (x ∘ e) n F) :
    Jets B x n (fun y => F (y ∘ e)) := by
  induction n generalizing F with
  | zero => trivial
  | succ n ih =>
    rw [Jets] at h ⊢
    refine ⟨h.1.comp x (f := fun y => y ∘ e) (by unfold Function.comp; fun_prop),fun i d => ?_⟩
    by_cases hi : i ∈ range e
    · obtain ⟨a,rfl⟩ := hi
      have eq : part (e a) d (fun y : Sector k => F (y ∘ e)) =
          fun y => part a d F (y ∘ e) := by
        funext y
        change deriv (fun t => F (line y (e a) d t ∘ e)) 0 = _
        simp only [line,Function.update_comp_eq_of_injective _ he]
        rfl
      rw [eq]
      exact ⟨(h.2 a d).1,ih (h.2 a d).2⟩
    have u (y : Sector k) (s : ℝ) : line y i d s ∘ e = y ∘ e := by
      funext a
      exact Function.update_of_ne (show e a ≠ i from fun q => hi ⟨a,q⟩) _ _
    rw [show part i d (fun y : Sector k => F (y ∘ e)) = 0 by
      funext y
      change deriv (fun t => F (line y i d t ∘ e)) 0 = 0
      simp [u]]
    exact ⟨by simpa,Jets.zero b⟩

-- (8.4) lists of coordinate derivatives, innermost first.
def jet : List (Fin k × Fin 2) → (Sector k → ℝ) → Sector k → ℝ
  | [], f => f
  | (i,d)::l,f => jet l (part i d f)

lemma jets_of_pure (hf : ContDiffAt ℝ n f x)
    (h : ∀ l : List (Fin k × Fin 2), 1 ≤ l.length → l.length ≤ n → |jet l f x| ≤ B) :
    Jets B x n f := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    rw [Jets]
    rw [Nat.cast_succ] at hf
    refine ⟨hf.of_le (by simp),fun i d => ⟨h [(i,d)] le_rfl (by simp),
      ih (part_smooth hf i d) ?_⟩⟩
    exact fun l _ hl => h ((i,d)::l) (by simp) (by simpa)

lemma jets_mixed {F : Sector k → Finset (Fin k) → ℝ}
    (h : ∀ A, Jets B x (n+1) (fun y => F y A)) (b : 0 ≤ B)
    (l : List (Op k)) (hl : l.length ≤ n+1) (A : Finset (Fin k)) :
    Jets (2^l.length*B) x (n+1-l.length) (fun y => mixed l F y A) := by
  induction l generalizing A with
  | nil => simpa [mixed] using h A
  | cons o l ih =>
    simp only [List.length_cons] at hl ⊢
    have le : l.length ≤ n+1 := by omega
    have u (A) := ih le A
    rw [show n+1-l.length = n+1-(l.length+1)+1 by omega] at u
    rcases o with ⟨i,_|d⟩
    · have e := (u A).sub (u (A.erase i))
      rw [show 2^l.length*B+2^l.length*B = 2^(l.length+1)*B by rw [pow_succ]; ring] at e
      exact e.mono le_rfl (Nat.le_succ _)
    have e := u A
    rw [Jets] at e
    exact ((e.2 i d).2).mono (by rw [pow_succ]; linarith [show 0 ≤ (2:ℝ)^l.length*B by positivity])
      le_rfl

end Orient.Concrete
