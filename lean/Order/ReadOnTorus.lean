import Order.GroupTests

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
    {G : Net b p y l q} {s : G.Sites} {M L N : ℕ} {D : Finset Lattice}
    {A : Vec (N*2) →ₗᵢ[ℝ] InputVec b} {f : Lattice → Fin N}

def placed (p₀ : Block.Frame D L) (f : Lattice → Fin N)
    (A : Vec (N*2) →ₗᵢ[ℝ] InputVec b) (z : InputVec b) :=
  p₀.extend (Block.field f (Block.evaluate A z))

lemma placed_continuous (p₀ : Block.Frame D L) (f : Lattice → Fin N)
    (A : Vec (N*2) →ₗᵢ[ℝ] InputVec b) : Continuous (placed p₀ f A) := by
  unfold placed
  simp only [Block.Frame.extend,Block.Frame.vector,Block.components,
    Block.field_apply,Block.evaluate_apply]
  fun_prop

lemma placed_read (read : G.Reads D s f A) (p₀ : Block.Frame D L) (z : InputVec b) :
    ∀ v ∈ D, G.readPatch s ((flatten b).symm z) v = placed p₀ f A z (p₀.atSite v) := by
  intro v hv
  rw [placed,p₀.extend_on _ hv,read z v hv]

lemma variation_line (openP : G.openAt s M) (sub : D ⊆ ball M) (read : G.Reads D s f A)
    (p₀ : Block.Frame D L) (z : InputVec b) (ζ : Lattice → ℝ) (T : Patch) (t : ℝ) :
    G.supported s D ζ ((flatten b).symm (t • variation D f A ζ T)) ∧
    ∀ v ∈ D, G.readPatch s ((flatten b).symm (z+t • variation D f A ζ T)) v =
      (placed p₀ f A z+t • p₀.testField ζ T) (p₀.atSite v) := by
  constructor
  · intro i h
    apply variation_support openP sub read ζ T i
    intro e
    apply h
    rw [map_smul]
    have lin (u : b.Space) : G.lift (t • u) i = t • G.lift u i := by
      unfold lift
      split <;> simp
    rw [lin,e,smul_zero]
  intro v hv
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,← placed_read read p₀ z v hv,
    Block.Frame.testField,Pi.smul_apply',Pi.smul_apply',p₀.read _ _ hv,p₀.extend_on _ hv,
    ← mul_smul (ζ v) (ζ v),← pow_two,← variation_read openP sub read ζ T hv]
  exact G.components_linear ..

end Orient.Vib.Pinned.Net
