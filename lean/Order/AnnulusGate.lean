import Order.BitLog
import Orient.Rec.Entropy
import Orient.Swap.Loc.Full

noncomputable section
open LJ LJ.Local Real Set
open scoped Classical
namespace Orient.Swap.Str
open Concrete

theorem annulus_probability {a : Params} {l : ℝ} {k : ℕ} {S : Set Plane} {x : Plane} {F : Patch}
    (hl : 0 < l) (ht : 0 < a.τ) (small : a.τ ≤ 1/1000)
    (h : FullPatch a l (2^k) S x F)
    (ok : ∀ z ∈ (lengths F 0 k).map (fun t => √(2^k)*t/a.b), z < 1) :
    End.siteBit a l k S x ∅ =
      exp (-(((lengths F 0 k).map (fun t => √(2^k)*t/a.b)).map (fun z => (wall z).toReal)).sum) := by
  let Y := spun (2^k) F 0
  have mem : Y ∈ placements S x (2^k) := spun_mem h 0
  have pos : 0 < factor S l a.τ (2^k) Y := zero_lt_one.trans_eq (spun_one h 0).symm
  have rotate (i : Fin 6) : Y ∘ turn i false = spun (2^k) F i := by
    funext v
    simp only [Function.comp_apply,Y,spun,Rec.Fibre.turn_hex,Rec.Fibre.turn_id]
  have gate : gateOn S l a.τ x (2^k) = 1 := by
    rw [Rec.Fibre.gate_formula hl ht small mem pos]
    simp only [rotate,spun_one h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    norm_num
  obtain ⟨m,p⟩ := Rec.Fibre.chart_of_gate hl ht small (zero_lt_one.trans_eq gate.symm)
  have A := Rec.Fibre.frame_of_factor hl ht small m p.ne'
  have B := Rec.Fibre.frame_of_factor hl ht small mem pos.ne'
  have root := m.1.trans mem.1.symm
  obtain ⟨i,first⟩ := Rec.Fibre.first_spoke hl A B root
  have agree := A.agree (B.rotate i) hl (by simpa using root) (by
    change chart S l a.τ x (2^k) (1,0) = Y (turn i false (eu 0))
    rw [Rec.Fibre.turn_eu,add_zero,first])
  rw [rotate] at agree
  have perm : (lengths (chart S l a.τ x (2^k)) 0 k).Perm (lengths F 0 k) := by
    have tests := Rec.Fibre.tests_perm (s := 2^k) (X := chart S l a.τ x (2^k))
      (Y := F) (z := 0) (one_le_pow₀ (by decide)) i (by
        intro v hv
        have le := Nat.le_succ_of_le (Rec.Fibre.in_ball.mp hv)
        rw [agree v (Rec.Fibre.in_ball.mpr le),spun,ite_eq_left le,add_zero])
    simpa only [lengths,zero_add,List.map_map,Function.comp_def] using tests.map frob
  have prod := ((perm.map (fun t => √(2^k)*t/a.b)).map wallWeight).prod_eq
  simp only [End.siteBit,Finset.notMem_empty,↓reduceIte,gate,one_mul,sub_sub_cancel,
    prod,Rec.wall_log _ ok]

theorem annulus_gate {a : Params} {l : ℝ} {k : ℕ} {S : Set Plane} {x : Plane} {F : Patch}
    (hl : 0 < l) (ht : 0 < a.τ) (small : a.τ ≤ 1/1000)
    (h : FullPatch a l (2^k) S x F)
    (ok : ∀ z ∈ (lengths F 0 k).map (fun t => √(2^k)*t/a.b), z < 1) :
    log (End.siteBit a l k S x ∅) =
      -(((lengths F 0 k).map (fun t => √(2^k)*t/a.b)).map (fun z => (wall z).toReal)).sum := by
  rw [annulus_probability hl ht small h ok,Real.log_exp]

end Orient.Swap.Str
