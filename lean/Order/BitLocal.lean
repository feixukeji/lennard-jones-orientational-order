import Order.StarShift

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.End
open Concrete Rec.Fibre

variable {S T : Set Plane} {x y : Plane} {s : ℕ} {P W : Patch} {l τ : ℝ}

lemma shift_positive (hl : 0 < l) (ht : 0 < τ) (small : τ ≤ 1/1000) (hs : 1 ≤ s)
    (h : nearView S T x y (10*s*l)) (g : 0 < gateOn S l τ x s) :
    gateOn S l τ x s = gateOn T l τ y s ∧
    ∃ a, ∀ v ∈ Concrete.ball (4*s+1),
      chart S l τ x s v = chart T l τ y s (turn a false v)+(x-y) := by
  let X := chart S l τ x s
  let Y := chart T l τ y s
  let W := shiftField s X (x-y)
  obtain ⟨m,p⟩ := chart_of_gate hl ht small g
  have A := frame_of_factor hl ht small m p.ne'
  have w : W ∈ placements T y s := shift_placement hl hs h A m
  have eq (v) (hv : v ∈ Concrete.ball (4*s+1)) : W v = X v-(x-y) := ite_eq_left hv
  have pos : 0 < factor T l τ s W := (factor_congr hl hs h A m.1 eq).symm ▸ p
  have gate : gateOn S l τ x s = gateOn T l τ y s := by
    rw [gate_formula hl ht small m p,gate_formula hl ht small w pos]
    refine congrArg (fun z : ℝ => min 1 (max 0 (z/6))) ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (factor_congr hl hs h (A.rotate a) (rotate_mem m a).1
      (W := W ∘ turn a false) (fun _ hv => eq _ ((turn_mem _ _).mpr hv))).symm
  obtain ⟨d,b⟩ := chart_of_gate hl ht small (gate ▸ g)
  have B := frame_of_factor hl ht small w pos.ne'
  have C := frame_of_factor hl ht small d b.ne'
  obtain ⟨a,first⟩ := first_spoke hl B C (w.1.trans d.1.symm)
  have agree := B.agree (C.rotate a) hl (by simpa using w.1.trans d.1.symm)
    (by change W (1,0) = Y (turn a false (eu 0)); rw [turn_eu,add_zero]; exact first.symm)
  refine ⟨gate,a,fun v hv => ?_⟩
  exact sub_eq_iff_eq_add.mp ((eq v hv).symm.trans (agree _ hv))

lemma shift_gate (hl : 0 < l) (ht : 0 < τ) (small : τ ≤ 1/1000) (hs : 1 ≤ s)
    (h : nearView S T x y (10*s*l)) :
    gateOn S l τ x s = gateOn T l τ y s := by
  by_cases g : 0 < gateOn S l τ x s
  · exact (shift_positive hl ht small hs h g).1
  by_cases b : 0 < gateOn T l τ y s
  · exact (shift_positive hl ht small hs h.symm b).1.symm
  exact le_antisymm ((le_of_not_gt g).trans (le_min zero_le_one (le_max_left _ _)))
    ((le_of_not_gt b).trans (le_min zero_le_one (le_max_left _ _)))

def siteBit (a : Params) (l : ℝ) (k : ℕ) (S : Set Plane) (x : Plane) (σ : Bits) :=
  let g := gateOn S l a.τ x (2^k)
  let r := lengths (chart S l a.τ x (2^k)) 0 k
  let t := g * (1-((r.map (fun z => √(2^k)*z/a.b)).map wallWeight).prod)
  if k ∈ σ then t else 1-t

theorem bit_local {a : Params} {k : ℕ}
    (hl : 0 < l) (ht : 0 < a.τ) (small : a.τ ≤ 1/1000)
    (h : nearView S T x y (10*(2^k:ℕ)*l)) (σ : Bits) :
    siteBit a l k S x σ = siteBit a l k T y σ := by
  have hs : 1 ≤ 2^k := one_le_pow₀ (by decide)
  have g := shift_gate hl ht small hs h
  by_cases pos : 0 < gateOn S l a.τ x (2^k)
  · obtain ⟨_,i,e⟩ := shift_positive hl ht small hs h pos
    have perm : (lengths (chart S l a.τ x (2^k)) 0 k).Perm
        (lengths (chart T l a.τ y (2^k)) 0 k) := by
      have p := tests_perm (X := chart S l a.τ x (2^k)) (Y := chart T l a.τ y (2^k))
        (z := x-y) hs i fun v hv => e _ (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hv)))
      simpa only [List.map_map,lengths,zero_add,Function.comp_def] using p.map frob
    have eq := ((perm.map (fun z => √(2^k)*z/a.b)).map wallWeight).prod_eq
    simp only [siteBit,g,eq]
  have zero := le_antisymm (le_of_not_gt pos) (le_min zero_le_one (le_max_left _ _))
  simp only [siteBit,← g,zero,zero_mul]

end Orient.Swap.End
