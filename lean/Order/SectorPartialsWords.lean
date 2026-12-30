import Order.SectorPartialsNorm
import Order.JetMotion

/-! Pull coordinate derivatives through maps that intertwine the two
coordinate lines. In `Run.partials` the last letter acts first. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.SectorPartials
open Concrete Swap.Jet

variable {k n : ℕ} {x : Sector k} {X : Cloud} {g : Fun} {f : Sector k → ℝ} {M : ℝ}

def WordData (X : Cloud) (M : ℝ) (n : ℕ) (g : Fun) :=
  Here X id n g M ∧ ∀ ops : Swap.Word, ops.length ≤ n → (∀ o ∈ ops, Allowed X o) →
    ContinuousAt (Run.partials ops g) id

private lemma append_dir (ops : Swap.Word) (o : Dir) (g : Fun) :
    Run.partials (ops ++ [o]) g = Run.partials ops (diff o g) := by
  induction ops with
  | nil => rfl
  | cons a ops ih => simp only [List.cons_append, Run.partials, ih]

private lemma word_succ :
    WordData X M (n+1) g ↔ |g id| ≤ M ∧ ContinuousAt g id ∧ ∀ o, Allowed X o →
      DifferentiableAt ℝ (fun t => g (Swap.Jet.line id o t)) 0 ∧ WordData X M n (diff o g) := by
  unfold WordData
  rw [Here]
  constructor
  · rintro ⟨⟨val, der⟩, cont⟩
    refine ⟨val, cont [] (by simp) (by simp), fun o ho =>
      ⟨(der o ho).1, (der o ho).2, ?_⟩⟩
    intro ops len mem
    rw [← append_dir]
    refine cont _ (by simpa using len) ?_
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact mem _ h
    exact (List.mem_singleton.mp h).symm ▸ ho
  rintro ⟨val, cont, der⟩
  refine ⟨⟨val, fun o ho => ⟨(der o ho).1, (der o ho).2.1⟩⟩, ?_⟩
  intro ops len mem
  induction ops using List.reverseRecOn with
  | nil => exact cont
  | append_singleton ops o _ =>
    rw [append_dir]
    exact (der o (mem o (by simp))).2.2 ops (by simpa using len)
      fun a ha => mem a (List.mem_append_left _ ha)

lemma pull (E : Sector k → Map) (cont : ContinuousAt E x) (atx : E x = id)
    (lines : ∀ a : Axis k, ∃ o, Allowed X o ∧
      ∀ y t, E (Concrete.line y a.1 a.2 t) = Swap.Jet.line (E y) o t)
    (h : WordData X M n g) : Data M x n (g ∘ E) := by
  have continuous (G : Fun) (hg : ContinuousAt G id) : ContinuousAt (G ∘ E) x :=
    (show ContinuousAt G (E x) by rwa [atx]).comp cont
  induction n generalizing g with
  | zero =>
    exact ⟨by rw [Function.comp_apply, atx]; exact h.1.value,
      continuous g (h.2 [] le_rfl (by simp))⟩
  | succ n ih =>
    obtain ⟨val, c, dh⟩ := word_succ.mp h
    refine ⟨by rw [Function.comp_apply, atx]; exact val, continuous g c, ?_⟩
    intro a
    obtain ⟨o, ho, line⟩ := lines a
    have eq (y : Sector k) : (g ∘ E) ∘ Concrete.line y a.1 a.2 =
        fun t => g (Swap.Jet.line (E y) o t) := by
      funext t
      simp only [Function.comp_apply, line]
    constructor
    · rw [eq, atx]
      exact (dh o ho).1
    have de : component a (g ∘ E) = diff o g ∘ E := by
      funext y
      rw [component, part, eq]
      rfl
    rw [de]
    exact ih (dh o ho).2

lemma push (E : Map → Sector k) (cont : ContinuousAt E id) (atx : E id = x)
    (lines : ∀ o, Allowed X o → ∃ a : Axis k,
      ∀ u t, E (Swap.Jet.line u o t) = Concrete.line (E u) a.1 a.2 t)
    (h : Data M x n f) : WordData X M n (f ∘ E) := by
  have continuous (F : Sector k → ℝ) (hf : ContinuousAt F x) : ContinuousAt (F ∘ E) id :=
    (show ContinuousAt F (E id) by rwa [atx]).comp cont
  induction n generalizing f with
  | zero =>
    refine ⟨?_, fun ops len _ => ?_⟩
    · rw [Here, Function.comp_apply, atx]
      exact h.1
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)]
    exact continuous f h.cont
  | succ n ih =>
    rw [word_succ]
    refine ⟨by rw [Function.comp_apply, atx]; exact h.1, continuous f h.cont, ?_⟩
    intro o ho
    obtain ⟨a, line⟩ := lines o ho
    have eq (u : Map) : (fun t => (f ∘ E) (Swap.Jet.line u o t)) =
        f ∘ Concrete.line (E u) a.1 a.2 := by
      funext t
      simp only [Function.comp_apply, line]
    constructor
    · rw [eq, atx]
      exact (h.2.2 a).1
    have de : diff o (f ∘ E) = component a f ∘ E := by
      funext u
      rw [diff, eq]
      rfl
    rw [de]
    exact ih (h.2.2 a).2

end Orient.Evo.SectorPartials
