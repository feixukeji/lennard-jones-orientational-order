import Orient.Rec.Fibre.Witness
import Orient.Rec.Tests

/-! Affine contrasts commute with arbitrary conditional means. -/
noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {u : Ω}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def Avg (Q : Measure Ω) (u : Ω) (f : Ω → E) :=
  Integrable f Q ∧ (∫ x, f x ∂Q) = f u

namespace Avg
variable {f g : Ω → E}
lemma const [IsProbabilityMeasure Q] (v : E) : Avg Q u (fun _ => v) :=
  ⟨integrable_const _,by simp⟩

omit [CompleteSpace E] in
lemma add (h : Avg Q u f) (k : Avg Q u g) : Avg Q u fun x => f x+g x :=
  ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2]⟩

omit [CompleteSpace E] in
lemma sub (h : Avg Q u f) (k : Avg Q u g) : Avg Q u fun x => f x-g x :=
  ⟨h.1.sub k.1,by rw [integral_sub h.1 k.1,h.2,k.2]⟩

omit [CompleteSpace E] in
lemma neg (h : Avg Q u f) : Avg Q u fun x => -f x := ⟨h.1.neg,by rw [integral_neg,h.2]⟩

omit [CompleteSpace E] in
lemma smul (a : ℝ) (h : Avg Q u f) : Avg Q u fun x => a • f x :=
  ⟨h.1.smul a,by rw [integral_smul,h.2]⟩

lemma map (h : Avg Q u f) (A : E →L[ℝ] F) : Avg Q u (fun x => A (f x)) :=
  ⟨A.integrable_comp h.1,(A.integral_comp_comm h.1).trans (congrArg A h.2)⟩

omit [CompleteSpace E] in
lemma sum {ι : Type} {s : Finset ι} {g : Ω → ι → E} (a : ∀ i ∈ s, Avg Q u fun x => g x i) :
    Avg Q u fun x => ∑ i ∈ s, g x i := by
  refine ⟨integrable_finsetSum _ (fun i m => (a i m).1),?_⟩
  rw [integral_finsetSum _ (fun i m => (a i m).1)]
  exact Finset.sum_congr rfl fun i hi => (a i hi).2

lemma pair {g : Ω → F} (h : Avg Q u f) (k : Avg Q u g) : Avg Q u fun x => (f x,g x) := by
  have a := (h.map (ContinuousLinearMap.inl ℝ E F)).add (k.map (ContinuousLinearMap.inr ℝ E F))
  simpa using a

lemma cols {a b : Ω → Plane} (m : Avg Q u a) (n : Avg Q u b) :
    Avg Q u fun x => columns (a x) (b x) :=
  m.pair (smul _ ((smul 2 n).sub m))

lemma gradient {P : Ω → Patch} (h : ∀ i, Avg Q u fun x => P x i) (s : ℕ) (v : Lattice) :
    Avg Q u fun x => grad (P x) s v := by
  unfold grad
  apply smul
  apply sum
  intro i _
  apply sum
  intro j _
  unfold Concrete.cell
  exact smul _ (cols (((h _).sub (h _)).add ((h _).sub (h _)))
    (((h _).sub (h _)).add ((h _).sub (h _))))

lemma contrast {P : Ω → Patch} (h : ∀ i, Avg Q u fun x => P x i) {s : ℕ}
    {f} (hf : f ∈ tests s) : Avg Q u fun x => f (P x) := by
  change f ∈ (List.finRange 6).flatMap (row s) at hf
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hf
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hk
  let T := fun x => P x ∘ turn k b
  have t : ∀ i, Avg Q u fun x => T x i := fun _ => h _
  rcases List.mem_append.mp hb with g|g
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp g
    exact (gradient t _ _).sub (gradient t _ _)
  split at g
  · obtain rfl := List.mem_singleton.mp g
    exact (cols ((t _).sub (t _)) ((t _).sub (t _))).sub
      (cols (((t _).sub (t _)).sub ((t _).sub (t _))) ((t _).sub (t _)))
  simp at g

lemma component [IsProbabilityMeasure Q] {G : Ω → Plane × Plane} (h : Avg Q u G)
    (d : ℕ) : Avg Q u fun x => axis d (G x) := by
  have m := h.map (ContinuousLinearMap.fst ℝ Plane Plane)
  have n := h.map (ContinuousLinearMap.snd ℝ Plane Plane)
  match d with
  | 0 => exact m.map (EuclideanSpace.proj 0)
  | 1 => exact m.map (EuclideanSpace.proj 1)
  | 2 => exact n.map (EuclideanSpace.proj 0)
  | 3 => exact n.map (EuclideanSpace.proj 1)
  | i+4 => simp [axis]; exact const _

lemma read [IsProbabilityMeasure Q] {P : Ω → Patch} (h : ∀ i, Avg Q u fun x => P x i)
    {k : ℕ} {a : Evidence} (hf : testAt k a ∈ tests (2^k)) :
    Avg Q u fun x => reading k a (P x) := by
  have m := (contrast h hf).component a.2.2.1
  unfold reading project
  split
  · exact smul _ m
  exact smul _ m.neg

lemma placed {b : Record} {Q : Measure b.Space} [IsProbabilityMeasure Q]
    (hi : Integrable id Q) (p : Period) (P : Patch) (i : Lattice) :
    Avg Q (∫ x, x ∂Q) fun x => moved p b x (P i) := by
  unfold moved
  split
  next h =>
    have m : Avg Q (∫ x, x ∂Q) id := ⟨hi,rfl⟩
    exact (const _).add ((m.map (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin b.free => Plane) h.choose)).sub (const _))
  exact const _

end Avg

lemma project_le (d : ℕ) (s : Bool) (G : Plane × Plane) : project d s G ≤ frob G := by
  have a (v : Plane) (i : Fin 2) : |v i| ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,norm_sq_coord]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_add_of_nonneg_left (sq_nonneg _)
  have b : ‖G.2‖ ≤ frob G := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have e : |axis d G| ≤ frob G := by
    match d with
    | 0 => exact (a G.1 0).trans (fst_le _)
    | 1 => exact (a G.1 1).trans (fst_le _)
    | 2 => exact (a G.2 0).trans b
    | 3 => exact (a G.2 1).trans b
    | i+4 => simp [axis,frob]
  unfold project
  split
  · exact (le_abs_self _).trans e
  exact (neg_le_abs _).trans e

end Orient.Rec.Fibre
