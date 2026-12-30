import Order.FrameRange
import Orient.Vib.Mod.Dual

/-! Norms of contrasts on a chart of the defect graph. -/
noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ}
    (G : Net b p y l q)

def chartAt (s : G.Sites) (N : ℕ) :=
  FlatAt G.frame N s ∧ Set.InjOn (fun v => (move G.frame v s).1) ↑(ball N)

def root (i : Fin b.free) : G.Sites := (G.ext.map i,0)

def response (phys : Bool) (s : G.Sites) (k : ℕ) (d : Mod.Test k) :
    b.Space →L[ℝ] Vec 4 :=
  let B := fourCoords.comp (testMap (List.get_mem _ d))
  let F : b.Space →ₗ[ℝ] Patch :=
    { toFun := fun u => G.diff phys u s
      map_add' := fun u v => funext fun i => by simpa using G.diff_linear phys u v 1 s i
      map_smul' := fun t v => funext fun i => by
        have zero : G.diff phys 0 s i = 0 := by
          have h := G.diff_linear phys 0 0 1 s i
          simpa only [one_smul,add_zero,left_eq_add] using h
        simpa [zero] using G.diff_linear phys 0 v t s i }
  (B.comp F).toContinuousLinearMap

def contrast (a : Params) (phys : Bool) (s : G.Sites) (k : ℕ) (d : Mod.Test k) :=
  (√(2^k)/(a.b*√a.β)) • (G.response phys s k d)

lemma chart_step (phys : Bool) {s : G.Sites} {N : ℕ} (h : G.chartAt s N)
    {v : Lattice} (hv : hex v ≤ N) (j : Fin 6) (hw : hex (v+eu j) ≤ N) (u : b.Space) :
    Vib.edge (G.diff phys u s) (eu j) v =
      G.components phys u (stride G.frame j (move G.frame v s)) -
        G.components phys u (move G.frame v s) := by
  have e := (h.1 v _ hv hw).1
  rw [add_sub_cancel_left,stride_single] at e
  rw [Vib.edge,G.diff_eq,G.diff_eq,e,sub_sub_sub_cancel_right]

lemma chart_sum (phys : Bool) {s : G.Sites} {N : ℕ} (h : G.chartAt s N)
    {ι : Type} {I : Finset ι} (v : ι → Lattice) (j : Fin 6) (inj : Set.InjOn v ↑I)
    (inside : ∀ i ∈ I, hex (v i) ≤ N ∧ hex (v i+eu j) ≤ N) (u : b.Space) :
    (∑ i ∈ I, ‖Vib.edge (G.diff phys u s) (eu j) (v i)‖^2) ≤ 2*G.gradient phys u := by
  let f i := move G.frame (v i) s
  have hf : Set.InjOn f ↑I := fun i hi k hk eq =>
    inj hi hk (h.2 (Rec.Fibre.in_ball.mpr (inside i hi).1)
      (Rec.Fibre.in_ball.mpr (inside k hk).1) (congrArg Prod.fst eq))
  rw [← G.stride_energy phys u j]
  refine sum_le_sum_of_injOn f hf (subset_univ _) (fun i hi => ?_) (fun _ _ _ => sq_nonneg _)
  rw [G.chart_step phys h (inside i hi).1 j (inside i hi).2]

end Orient.Vib.Pinned.Net
