import Order.WallChart

/-! Intrinsic wall coordinates on the same graph as the smooth energy.
The indices retain all the repetitions of the dihedral test list. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete FinVol

abbrev TestIndex (b : Record) (m : ℕ) :=
  Fin b.free × (Σ k : Fin (m+1), Mod.Test k.val)

def testsAt (r : Run) (j : ℕ) (p : Period) (b : Record) (y : b.Space) :
    Finset (TestIndex b (r.a.topBit j)) :=
  univ.filter fun i => deep r j p b y i.1 i.2.1.val

namespace Net
variable {b : Record} {p : Period} {y : b.Space} {l q c C : ℝ}
  (G : Net b p y l q) {m : ℕ}

def operator (a : Params) (i : TestIndex b m) : InputVec b →L[ℝ] Vec 4 :=
  (G.contrast a false (G.root i.1) i.2.1.val i.2.2).comp (flatten b).symm.toContinuousLinearMap

def fee (a : Params) (n : ℕ) (i : TestIndex b m) (u : InputVec b) :=
  Mod.penalty (Radial.join n) (G.operator a i u)

def lattice (F : b.Space → ℝ) (a : Params) (n : ℕ) (I : Finset (TestIndex b m))
    (u : InputVec b) := F ((flatten b).symm u) + ∑ i ∈ I, G.fee a n i u

lemma fee_bound (a : Params) (n : ℕ) (i : TestIndex b m) :
    ContDiff ℝ 2 (G.fee a n i) ∧ ∃ M : ℝ, ∀ x v,
      Mod.D₂ (G.fee a n i) x v v ∈ Set.Icc 0 (M*‖v‖^2) := by
  unfold fee
  simpa only [zero_add] using affine_penalty n 0 (G.operator a i)

lemma lattice_bounds {F : b.Space → ℝ} (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (a : Params) (n : ℕ) (I : Finset (TestIndex b m)) :
    ContDiff ℝ 2 (G.lattice F a n I) ∧ ∃ M : ℝ, ∀ x v,
      Mod.D₂ (G.lattice F a n I) x v v ∈
        Set.Icc (c*G.gradient false ((flatten b).symm v)) (M*‖v‖^2) := by
  obtain ⟨smooth,M,base⟩ := Net.bounded bound hc hC (flatten b).symm.toContinuousLinearMap
  simp only [Function.comp_def,ContinuousLinearEquiv.coe_coe] at smooth base
  choose N pay using fun i : TestIndex b m => (G.fee_bound a n i).2
  have sm (i : TestIndex b m) (_ : i ∈ I) := (G.fee_bound a n i).1
  refine ⟨smooth.add (ContDiff.sum sm),M+∑ i ∈ I, N i,fun x v => ?_⟩
  unfold lattice
  rw [Mod.hess_add smooth (ContDiff.sum sm),Mod.hess_sum _ _ sm,add_mul,sum_mul]
  exact ⟨(base x v).1.trans (le_add_of_nonneg_right (sum_nonneg fun i _ => (pay i x v).1)),
    add_le_add (base x v).2 (sum_le_sum fun i _ => (pay i x v).2)⟩

theorem lattice_path {F : b.Space → ℝ} (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (a : Params) (n : ℕ) (I : Finset (TestIndex b m)) :
    Nonempty (MassPath (G.lattice F a n I)) := by
  obtain ⟨smooth,M,hess⟩ := G.lattice_bounds bound hc hC a n I
  exact has_path fun _ ht => massive_smooth smooth (M := M)
    (fun x v => ⟨(mul_nonneg hc.le (G.gradient_nn _ _)).trans (hess x v).1,(hess x v).2⟩) ht

lemma erase_wall {F : b.Space → ℝ} (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (a : Params) (n : ℕ) (I : Finset (TestIndex b m)) (i : TestIndex b m) (hi : i ∈ I) :
    ∀ x v, Mod.D₂ (G.fee a n i) x v v ≤ Mod.D₂ (G.lattice F a n I) x v v := by
  obtain ⟨smooth,_,hess⟩ := G.lattice_bounds bound hc hC a n (I.erase i)
  have eq : G.lattice F a n I = fun u => G.lattice F a n (I.erase i) u + G.fee a n i u := by
    funext u
    unfold lattice
    rw [add_assoc,sum_erase_add _ _ hi]
  intro x v
  rw [eq,Mod.hess_add smooth (G.fee_bound a n i).1]
  exact le_add_of_nonneg_left ((mul_nonneg hc.le (G.gradient_nn _ _)).trans (hess x v).1)

end Net
end Orient.Vib.Pinned
