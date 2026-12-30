import Order.GraphTail

noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl Block

variable {b : Record} {p : Period} {y : b.Space} {l q e C t : ℝ}
    {m k N L : ℕ} {D : Finset Lattice} {a : Params} {U : Correction}
    {f : Lattice → Fin N} {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b}
    {h : Fin N ↪ Vib.Sites L} {F : InputVec b → ℝ}

lemma graph_equality (p₀ : Frame D L) (path : MassPath F)
    (ref : Mod.Valid a U l e C L) (cov : Covers D f h p₀.base) (ht : 0 < t)
    (z : Sample (b.free*2) (Mod.dim L)) (ζ : Lattice → ℝ) (pos : 0 < weightSum D ζ)
    (r : ℝ) :
    let V := path.chart ht E
    let W := ref.chart m k ht (Mod.embed h)
    let P := testPatch D r (√(2*t)) ζ (Block.field f (gap V W z))
    (∃ w : Plane, ∀ v ∈ D, placed p₀ f E z.1 (p₀.atSite v) - P v =
      (Mod.pack L).symm z.2 (p₀.atSite v) + w) ∧
    (⟪variation D f E ζ P,z.1⟫ - tested ζ P (p₀.value z.2) =
      normSq (cutoff D ζ * Block.components D P)) ∧
    (tested ζ P (fun i => netDrift V W (graphTilt path t E) z (Block.coord D f i)) =
      fderiv ℝ (massive F t) z.1 (variation D f E ζ P) -
        tested ζ P (p₀.readForce a U l t m k z.2)) := by
  intro V W P
  let Q := Block.field f (Block.gap V W z)
  have axis (i : Block.Index D) :
      W.A (Block.coord D f i) = Mod.pack L (p₀.basis i) := by
    change Mod.embed h (Block.coord D f i) = _
    rw [Block.coord, axis_atom, cover_at p₀ cov _ (slot_mem D i)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · let w := if 1 ≤ √(2*t)*r then (0 : Plane) else cutMean D ζ Q
    refine ⟨w, fun v hv => ?_⟩
    have shift : P v = Q v - w := by
      change testPatch D r (√(2*t)) ζ Q v = _
      unfold testPatch w
      split
      · exact (sub_zero _).symm
      · rfl
    have read : Q v = Block.field f (evaluate E z.1) v - (Mod.pack L).symm z.2 (p₀.atSite v) := by
      ext j
      simp only [Q, Block.field_apply, Block.gap, LinearMap.sub_apply, evaluate_apply, V, W,
        MassPath.chart, Mod.Valid.chart, Mod.axis_value, cover_at p₀ cov v hv, PiLp.sub_apply]
    rw [placed, p₀.extend_on _ hv, shift, read]
    abel
  · have eval (i : Block.Index D) : Block.components D Q i =
        ⟪E (Block.coord D f i), z.1⟫ - p₀.value z.2 i := by
      change Block.gap V W z (Block.coord D f i) = _
      rw [Block.gap, LinearMap.sub_apply, evaluate_apply, evaluate_apply, axis]
      rfl
    have mass : tested ζ P (Block.components D Q) = normSq (cutoff D ζ * Block.components D P) :=
      test_mass pos Q r (√(2*t))
    rw [← mass, variation, sum_inner]
    simp only [tested, eval, real_inner_smul_left, mul_sub, sum_sub_distrib, mul_assoc]
  · have drift (i : Block.Index D) :
        netDrift V W (graphTilt path t E) z (Block.coord D f i) =
          fderiv ℝ (massive F t) z.1 (E (Block.coord D f i)) - p₀.readForce a U l t m k z.2 i := by
      unfold V
      rw [graph_tilt, axis]
      rfl
    simp only [tested, drift, variation, map_sum, map_smul, smul_eq_mul, mul_sub,
      sum_sub_distrib, mul_assoc]

end Orient.Vib.Pinned.Net
