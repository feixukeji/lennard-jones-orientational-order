import Orient.Rec.Fibre.Hats

/-! FJM on an arbitrary finite lattice parallelogram, in operator norm.
The area of the unit triangle cancels from both sides. -/
noncomputable section
open LJ LJ.Local Set Filter MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre.Mesh
open Rigid

def square (n : ℕ) := Finset.range n ×ˢ Finset.range n
def sumFaces (n : ℕ) (P : Concrete.Patch) (f : Rigid.Op → ℝ) :=
  ∑ a ∈ square n, (f (face P (lo a.1 a.2)) + f (reverseFace P (hi a.1 a.2)))

lemma index {n i j} : (i,j) ∈ square n ↔ i < n ∧ j < n := by
  simp [square]

lemma pieces (n : ℕ) : tile n =ᵐ[volume] ⋃ a ∈ square n, piece a.1 a.2 := by
  refine (partition n).trans (Eventually.of_forall fun x => propext ?_)
  simp only [mem_iUnion,exists_prop,Prod.exists,square,Finset.mem_product]
  grind

lemma piece_sum {n : ℕ} {f : Plane → ℝ} (h : IntegrableOn f (tile n)) :
    (∫ x in tile n, f x) = ∑ a ∈ square n, ((∫ x in lower a.1 a.2, f x) +
      (∫ x in upper a.1 a.2, f x)) := by
  have m (a : ℕ × ℕ) : MeasurableSet (piece a.1 a.2) :=
    ((lower_open _ _).union (upper_open _ _)).measurableSet
  have d : (↑(square n) : Set (ℕ × ℕ)).Pairwise
      (Function.onFun Disjoint fun a => piece a.1 a.2) := by
    intro a _ b _ ne
    exact Set.disjoint_left.mpr fun x ha hb => ne (Prod.ext
      ((floor_eq ha).1.symm.trans (floor_eq hb).1) ((floor_eq ha).2.symm.trans (floor_eq hb).2))
  have i (a) (ha : a ∈ square n) : IntegrableOn f (piece a.1 a.2) :=
    h.mono_set (subset (index.mp ha).1 (index.mp ha).2)
  rw [setIntegral_congr_set (pieces n),integral_biUnion_finset _ (fun a _ => m a) d i]
  exact Finset.sum_congr rfl fun a ha => setIntegral_union (split _ _)
    (upper_open _ _).measurableSet ((i a ha).mono_set subset_union_left)
    ((i a ha).mono_set subset_union_right)

lemma integrate_faces (n : ℕ) (P : Concrete.Patch) (f : Rigid.Op → ℝ)
    (hf : IntegrableOn (fun x => f (fderiv ℝ (interp (Concrete.box n) P) x)) (tile n)) :
    (∫ x in tile n, f (fderiv ℝ (interp (Concrete.box n) P) x)) = volume.real tri * sumFaces n P f := by
  rw [piece_sum hf,sumFaces,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ h
  obtain ⟨a,b⟩ := index.mp h
  have m : lo i j ∈ Concrete.box n := by simp [Concrete.box,lo]; omega
  have u : lo i j+(1,0) ∈ Concrete.box n := by simp [Concrete.box,lo]; omega
  have v : lo i j+(0,1) ∈ Concrete.box n := by simp [Concrete.box,lo]; omega
  have m' : hi i j ∈ Concrete.box n := by simp [Concrete.box,hi]; omega
  have u' : hi i j-(1,0) ∈ Concrete.box n := by simp [Concrete.box,hi]; omega
  have v' : hi i j-(0,1) ∈ Concrete.box n := by simp [Concrete.box,hi]; omega
  dsimp only
  rw [mul_add]
  congr 1
  · refine Eq.trans (setIntegral_congr_fun (lower_open i j).measurableSet
      (g := fun _ => f (face P (lo i j))) (fun x hx => congrArg f (derivative P m u v hx))) ?_
    rw [setIntegral_const,lower_area,smul_eq_mul]
  refine Eq.trans (setIntegral_congr_fun (upper_open i j).measurableSet
    (g := fun _ => f (reverseFace P (hi i j))) (fun x hx => congrArg f (reverse_derivative P m' u' v' hx))) ?_
  rw [setIntegral_const,upper_area,smul_eq_mul]

def DiscreteRigidity (C : ℝ) :=
  ∀ n : ℕ, 0 < n → ∀ P, ∃ θ, sumFaces n P (fun A => ‖A-Q θ‖^2) ≤ C * sumFaces n P strain

theorem square_rigidity (rig : Rigidity) : ∃ C, 0 < C ∧ DiscreteRigidity C := by
  obtain ⟨C,hC,w⟩ := rig _ tile_shape
  refine ⟨C,hC,fun n hn P => ?_⟩
  have e : Estimate (tile n) C := by
    have u : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [← scale u]; exact w 0 n 0 u
  let g := interp (Concrete.box n) P
  obtain ⟨K,hK⟩ := interp_lip (Concrete.box n) P
  have h : ∃ K, LipschitzOnWith K g (tile n) := ⟨K,hK.lipschitzOnWith⟩
  obtain ⟨θ,t⟩ := e _ h
  have a := integrate_faces n P (fun A => ‖A-Q θ‖^2) (loss_integrable (tile_bounded _) (tile_open _) h θ)
  have b := integrate_faces n P strain (energy_integrable (tile_bounded _) (tile_open _) h)
  refine ⟨θ,le_of_mul_le_mul_left ?_ area_pos⟩
  rw [← a,mul_left_comm,← b]
  exact t

end Orient.Rec.Fibre.Mesh
