import Order.WeightedSubtraction

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} {G : Net b p y l q}
    {s : G.Sites} {N d : ℕ} {f : Lattice → Fin N} {A : Vec (N*2) →ₗᵢ[ℝ] InputVec b}

theorem read_any (openP : G.openAt s d) {D : Finset Lattice} (sub : D ⊆ ball d)
    (read : G.Reads D s f A) (w : InputVec b) :
    let X := Block.field f (evaluate A w)
    Swap.Str.mass₂ D X ≤ ‖w‖^2 ∧
    Swap.Str.gradient D X ≤ 12*G.gradient false ((flatten b).symm w) := by
  intro X
  let u := (flatten b).symm w
  have eq (v) (hv : v ∈ D) : X v = G.readPatch s u v := read w v hv
  constructor
  · rcases D.eq_empty_or_nonempty with empty | ne
    · rw [empty,Swap.Str.mass₂,sum_empty]
      exact sq_nonneg _
    obtain ⟨g,inj,hg⟩ := G.labels_on openP sub ne
    rw [← unflatten_mass]
    refine le_trans (b := ∑ i ∈ D.image g, ‖u i‖^2) (le_of_eq ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    rw [sum_image inj]
    refine sum_congr rfl fun v hv => ?_
    rw [eq v hv,readPatch,components,LinearIsometryEquiv.norm_map,← hg v hv,G.at_map]
  refine le_trans (le_of_eq ?_) (G.read_gradient openP D sub u)
  refine sum_congr rfl fun e he => ?_
  obtain ⟨start,stop⟩ := mem_filter.mp he
  rw [eq _ stop,eq _ (mem_product.mp start).1]

end Orient.Vib.Pinned.Net

namespace Orient.Vib.Block
open Concrete

theorem read_torus {N M : ℕ} {D : Finset Lattice} (fit : Fits D M)
    {f : Lattice → Fin N} {r : Fin N ↪ Sites M} {i : Sites M}
    (h : Covers D f r i) (w : Vec (Mod.dim M)) :
    let X := field f (evaluate (Mod.embed r) w)
    Swap.Str.mass₂ D X ≤ ‖w‖^2 ∧
    Swap.Str.gradient D X ≤ 6*Mod.edges ((Mod.pack M).symm w) := by
  intro X
  let u := (Mod.pack M).symm w
  have eq (v) (hv : v ∈ D) : X v = periodic u i v := h.evaluate_field w v hv
  obtain ⟨mass,grad⟩ := Frame.energy (D := D) (M := M) ⟨i,fit⟩ u
  constructor
  · refine le_trans (le_of_eq ?_) (mass.trans_eq (Mod.unpack_sq w))
    exact sum_congr rfl fun v hv => by rw [eq v hv]
  refine le_trans (le_of_eq ?_) grad
  refine sum_congr rfl fun e he => ?_
  obtain ⟨start,stop⟩ := mem_filter.mp he
  rw [eq _ stop,eq _ (mem_product.mp start).1]

end Orient.Vib.Block
