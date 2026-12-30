import Order.WallMotion

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete Block FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q t e C : ℝ} {G : Net b p y l q}
    {s : G.Sites} {N L : ℕ} {f : Lattice → Fin N} {h : Fin N ↪ Vib.Sites L}
    {D : Finset Lattice} {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b} {K : InputVec b → ℝ}
    {a : Params} {U : Correction}

def patchGap (G : Net b p y l q) (s : G.Sites) (i : Vib.Sites L)
    (z : Sample (b.free*2) (Mod.dim L)) : Patch :=
  G.readPatch s ((flatten b).symm z.1) - periodic ((Mod.pack L).symm z.2) i

lemma local_sync (P : MassPath K) (ht : 0 < t) (ref : Mod.Valid a U l e C L)
    (top k : ℕ) (i : Vib.Sites L) (read : G.Reads D s f E) (cover : Covers D f h i)
    {B M : ℝ} (box : CommonBox (P.chart ht E) (ref.chart top k ht (Mod.embed h))
      (region D f) B M (√(2*t))) :
    ∃ J : Plan (b.free*2) (Mod.dim L), Coupled (probability (P.energy t))
      (Mod.measure (regularBase a U top l k (M := L)) t) J ∧
      Budget J (fun z => Swap.Str.gradient D (G.patchGap s i z)) (Cpl.constant B) := by
  let V := P.chart ht E
  let T := ref.chart top k ht (Mod.embed h)
  obtain ⟨J,hJ⟩ := Cpl.sync V T commonNoise
  refine ⟨J,hJ.1,?_⟩
  have eq : (fun z => Swap.Str.gradient D (G.patchGap s i z)) =
      Cpl.energy V T (region D f).diff := by
    funext z
    have same (v) (hv : v ∈ D) : G.patchGap s i z v = Block.field f (Block.gap V T z) v := by
      rw [patchGap,Pi.sub_apply,← read z.1 v hv,← cover.evaluate_field z.2 v hv]
      rfl
    change Swap.Str.gradient D (G.patchGap s i z) = _
    refine Eq.trans (b := Swap.Str.gradient D (Block.field f (Block.gap V T z))) ?_ ?_
    · refine sum_congr rfl fun w hw => ?_
      obtain ⟨start,stop⟩ := mem_filter.mp hw
      rw [same _ stop,same _ (mem_product.mp start).1]
    rw [Swap.Str.gradient,← sum_point,Cpl.energy,Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    simp only [EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs,
      chart_edge_eval,← gap_eval,LinearMap.map_sub,Block.field_apply]
  rw [eq]
  exact ⟨Cpl.Box.energy_int hJ.1 _,(box.local_bound brascampLieb hJ).1⟩

end Orient.Vib.Pinned.Net
