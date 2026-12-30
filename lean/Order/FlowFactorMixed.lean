import Order.FlowFactorDefs
import Order.MixedExpProduct

/-! Mixed operations on a family of faces and on a common scalar factor. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow.Factor
open Concrete Thin

variable {k n : ℕ} {s : Set (Args k)} {x : Args k} {f : SectorFn k}
  {g : Args k → ℝ} {m : Fin k} {b : List (Op k)} {B : Finset (Fin k)}

-- Strip the innermost operation. A deletion uses two faces, whereas a
-- coordinate derivative consumes one order of the zero bound.
lemma mixed_zero (hs : IsOpen s) (hx : x ∈ s) (sm : SmoothOn n s f)
    (flat : ∀ B, SectorPartials.Data 0 x n (fun y => f y B))
    (b : List (Op k)) (len : b.length ≤ n) (B) : mixed b f x B = 0 := by
  induction b using List.reverseRecOn generalizing n f B with
  | nil =>
    cases n <;> exact abs_nonpos_iff.mp (flat B).1
  | append_singleton b o ih =>
    rw [MixedExp.append]
    simp only [List.length_append,List.length_singleton] at len
    rcases o with ⟨i,_|d⟩
    · have e : mixed b (mixed [(i,none)] f) x B =
          mixed b f x B - mixed b f x (B.erase i) := by
        rw [← mixed_erase]
        exact mixed_sub hs sm (g := fun y A => f y (A.erase i)) (fun _ => sm _)
          b (by omega) hx B
      rw [e,ih sm flat (by omega),ih sm flat (by omega),sub_self]
    cases n with
    | zero => omega
    | succ n =>
      exact ih (sm.mixed hs [(i,some d)] (m := n) le_rfl)
        (fun A => ((flat A).2.2 (i,d)).2) (by omega) B

private lemma ignores_faces (g : Args k → ℝ) (b : List (Op k)) (x : Args k) (B C) :
    mixed b (fun y _ => g y) x B = mixed b (fun y _ => g y) x C := by
  induction b generalizing x B C with
  | nil => rfl
  | cons o b ih =>
    rcases o with ⟨i,_|d⟩
    · simp only [mixed]
      exact congrArg₂ (· - ·) (ih x B C) (ih x (B.erase i) (C.erase i))
    exact congrArg (fun h : ℝ → ℝ => deriv h 0) (funext fun t =>
      ih (Concrete.line x i d t) B C)

lemma only_partials (on' : mixed b (fun y _ => g y) x B ≠ 0) :
    ∀ o ∈ b, o.2 ≠ none := by
  suffices h : ∀ o ∈ b, o.2 = none → ∀ y C, mixed b (fun v _ => g v) y C = 0 from
    fun o ho e => on' (h o ho e x B)
  clear on'
  induction b with
  | nil => simp
  | cons a b ih =>
    intro o ho eq y C
    rcases List.mem_cons.mp ho with rfl|mem
    · rcases o with ⟨i,_|d⟩
      · rw [mixed,sub_eq_zero]
        exact ignores_faces ..
      contradiction
    rcases a with ⟨i,_|d⟩ <;> simp [mixed,ih o mem eq]

private lemma ignores_coord (ind : ∀ y v, g (Function.update y m v) = g y)
    (b : List (Op k)) (x y : Args k) (e : ∀ i, i ≠ m → x i = y i) (B) :
    mixed b (fun v _ => g v) x B = mixed b (fun v _ => g v) y B := by
  induction b generalizing x y B with
  | nil =>
    have h : Function.update x m (y m) = y := by
      funext i
      by_cases hi : i = m
      · simp [hi]
      rw [Function.update_of_ne hi,e i hi]
    exact (ind x (y m)).symm.trans (congrArg g h)
  | cons o b ih =>
    rcases o with ⟨i,_|d⟩
    · exact congrArg₂ (· - ·) (ih _ _ e B) (ih _ _ e (B.erase i))
    simp only [mixed]
    refine congrArg (fun h : ℝ → ℝ => deriv h 0) (funext fun t => ih _ _ ?_ B)
    intro l hl
    by_cases eq : l = i
    · subst l
      rw [Function.update_self,Function.update_self,e i hl]
    rw [Function.update_of_ne eq,Function.update_of_ne eq,e l hl]

lemma missing (ind : ∀ y v, g (Function.update y m v) = g y)
    (hit : ∃ o ∈ b, o.1 = m) (x : Args k) (B) : mixed b (fun y _ => g y) x B = 0 := by
  induction b generalizing x B with
  | nil => simp at hit
  | cons a b ih =>
    obtain ⟨o,ho,e⟩ := hit
    rcases List.mem_cons.mp ho with rfl|mem
    · rcases o with ⟨i,_|d⟩
      · rw [mixed,sub_eq_zero]
        exact ignores_faces ..
      change i = m at e
      subst i
      have const (v : Plane) : mixed b (fun y _ => g y) (Function.update x m v) B =
          mixed b (fun y _ => g y) x B :=
        ignores_coord ind _ _ _ (fun _ h => Function.update_of_ne h _ _) B
      simp only [mixed,const,deriv_const]
    have h := ih ⟨o,mem,e⟩
    rcases a with ⟨i,_|d⟩ <;> simp [mixed,h]

lemma scalar_congr {h : Args k → ℝ} (e : g =ᶠ[𝓝 x] h) (b : List (Op k)) (B) :
    mixed b (fun y _ => g y) x B = mixed b (fun y _ => h y) x B :=
  Gas.mixed_congr (e.mono fun _ eq => funext fun _ => eq) b B

lemma record_word {p : Period} (inj : Function.Injective (p.wrap ∘ x))
    (pure : ∀ o ∈ b, o.2 ≠ none) (G : Swap.Jet.Fun) (y : Args k) (B) :
    mixed b (fun v _ => G (SectorPartials.record p x v)) y B =
      Run.partials (directions p x b) G (SectorPartials.record p x y) := by
  induction b generalizing y with
  | nil => rfl
  | cons o b ih =>
    have tail : ∀ w ∈ b, w.2 ≠ none := fun w hw => pure w (List.mem_cons_of_mem _ hw)
    rcases o with ⟨i,_|d⟩
    · exact (pure _ (List.mem_cons_self ..) rfl).elim
    change deriv (fun t => mixed b (fun v _ => G (SectorPartials.record p x v))
      (Concrete.line y i d t) B) 0 =
      Run.partials ((p.wrap (x i),d)::directions p x b) G (SectorPartials.record p x y)
    simp only [ih tail,SectorPartials.record_line inj (i,d)]
    rfl

end Orient.Evo.Flow.Factor
