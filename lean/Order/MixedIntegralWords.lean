import Order.MixedIntegralStep

/-! A deletion is a difference of two faces. A coordinate operation
uses the same line on every face, including faces with that label erased. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.MixedIntegral
open Concrete SectorPartials
open Thin (SectorFn)

variable {k n : ℕ} {s : Set (Sector k)} {M N : ℝ}
  {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

-- Each step consumes one letter. For a deletion, one extra order of
-- differentiability is available. Equalities are local to the open set.
private lemma sub_data (hs : IsOpen s) {f g w : Sector k → ℝ}
    (hf : ∀ y ∈ s, Data M y (n+1) f) (hg : ∀ y ∈ s, Data N y (n+1) g)
    (eq : ∀ y ∈ s, w y = f y - g y) : ∀ y ∈ s, Data (M+N) y n w := by
  induction n generalizing f g w with
  | zero =>
    intro y hy
    refine ⟨?_, ((hf y hy).cont.sub (hg y hy).cont).congr
      ((hs.eventually_mem hy).mono fun z hz => (eq z hz).symm)⟩
    rw [eq y hy]
    exact (abs_sub _ _).trans (add_le_add (value (hf y hy)) (value (hg y hy)))
  | succ n ih =>
    intro y hy
    have step (i : Axis k) (z : Sector k) (hz : z ∈ s) :
        HasDerivAt (w ∘ line z i.1 i.2) (component i f z - component i g z) 0 :=
      (((hf z hz).2.2 i).1.hasDerivAt.sub ((hg z hz).2.2 i).1.hasDerivAt).congr_of_eventuallyEq
        ((near hs hz i).mono fun _ hu => eq _ hu)
    refine ⟨?_, ((hf y hy).cont.sub (hg y hy).cont).congr
      ((hs.eventually_mem hy).mono fun z hz => (eq z hz).symm), fun i => ?_⟩
    · rw [eq y hy]
      exact (abs_sub _ _).trans (add_le_add (value (hf y hy)) (value (hg y hy)))
    exact ⟨(step i y hy).differentiableAt, ih (f := component i f) (g := component i g)
      (fun z hz => ((hf z hz).2.2 i).2) (fun z hz => ((hg z hz).2.2 i).2)
      (fun z hz => (step i z hz).deriv) y hy⟩

private lemma Family.deletion {F G : α → Sector k → ℝ} {f g : Sector k → ℝ}
    (h : Family μ s M (n+1) F f) (j : Family μ s N (n+1) G g) (hs : IsOpen s) :
    Family μ s (M+N) n (fun a y => F a y - G a y) (fun y => f y - g y) := by
  refine ⟨fun y hy => (h.meas y hy).sub (j.meas y hy),
    fun a => sub_data hs (h.data a) (j.data a) (fun _ _ => rfl), ?_⟩
  intro y hy
  rw [h.eq y hy, j.eq y hy, integral_sub (h.integrable hy) (j.integrable hy)]

theorem words (hs : IsOpen s) {F : α → SectorFn k} {g : SectorFn k}
    (base : ∀ A, Family μ s M 7 (fun a y => F a y A) (fun y => g y A))
    (l : List (Op k)) (len : n + l.length = 7) (A : Finset (Fin k)) :
    ∃ B, Family μ s B n (fun a y => mixed l (F a) y A) (fun y => mixed l g y A) := by
  induction l generalizing n A with
  | nil =>
    simp only [List.length_nil, add_zero] at len
    subst n
    exact ⟨M, base A⟩
  | cons o l ih =>
    rw [List.length_cons] at len
    have prev := ih (n := n+1) (by omega)
    obtain ⟨B, u⟩ := prev A
    rcases o with ⟨i, _|d⟩
    · obtain ⟨C, v⟩ := prev (A.erase i)
      exact ⟨B+C, u.deletion v hs⟩
    exact ⟨B, u.step hs (i,d)⟩

end Orient.Evo.MixedIntegral
