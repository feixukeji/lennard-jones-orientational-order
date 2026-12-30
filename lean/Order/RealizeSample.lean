import Order.GraphDrive
import Order.LocalEnergy

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma realize_sample (s : G.Sites) (S : Finset Lattice) (zero : (0:Lattice) ∈ S) :
    ∃ M : ℕ, ∃ i : Vib.Sites M, ∃ A : InputVec b →L[ℝ] Field M,
      ∀ w, ∀ v ∈ S, relative i (A w) v = G.sampleMap false s v w := by
  let R := S.sup rad
  let M := 2*R + 1
  have hm : 0 < M := Nat.succ_pos _
  let i : Vib.Sites M := (⟨0, hm⟩, ⟨0, hm⟩)
  have fit : Block.Fits S M := by
    intro v hv u hu
    have rv : rad v ≤ R := Finset.le_sup (f := rad) hv
    have ru : rad u ≤ R := Finset.le_sup (f := rad) hu
    unfold rad at rv ru
    unfold M
    omega
  let A : InputVec b →ₗ[ℝ] Field M :=
    ∑ v ∈ S, (LinearMap.single ℝ (fun _ : Vib.Sites M => Plane) (translation hm v i)).comp
      (G.sampleMap false s v).toLinearMap
  refine ⟨M, i, A.toContinuousLinearMap, ?_⟩
  intro w v hv
  have put : A w = ∑ u ∈ S,
      (Pi.single (translation hm u i) (G.sampleMap false s u w) : Field M) := by
    unfold A
    rw [LinearMap.sum_apply]
    rfl
  have read (u : Lattice) (hu : u ∈ S) :
      periodic (A w) i u = G.sampleMap false s u w := by
    rw [FinVol.reindex hm, put, Finset.sum_apply, sum_eq_single_of_mem u hu]
    · rw [Pi.single_eq_same]
    intro z hz ne
    obtain ⟨a, b, c, d⟩ := fit u hu z hz
    exact Pi.single_eq_of_ne (fun eq => ne (Mod.local_inj hm i a b c d eq).symm) _
  have base : A w i = 0 := by
    rw [← at_zero (A w) i, read 0 zero]
    exact G.diff_zero false ((flatten b).symm w) s
  change periodic (A w) i v - A w i = _
  rw [read v hv, base, sub_zero]

end Orient.Vib.Pinned.Net
