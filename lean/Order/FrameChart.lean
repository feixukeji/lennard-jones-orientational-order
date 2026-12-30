import Order.TestWork

noncomputable section
open LJ Real Finset
namespace Orient.Vib.Block
open Concrete FinVol Cpl

variable {D : Finset Lattice} {M L N : ℕ} {x c C t : ℝ} {a : Params} {U : Correction}
    {f : Lattice → Fin N} {s : Fin N ↪ Sites L} {v : Fin N ↪ Sites M}

lemma cover_at (p : Frame D L) (hs : Covers D f s p.base) (j : Lattice)
    (hj : j ∈ D) : s (f j) = p.atSite j := by
  by_contra ne
  let u : Field L := fun i => if i = s (f j) then !₂[1,0] else 0
  have e := hs j hj u
  rw [reindex p.pos] at e
  change u (s (f j)) = u (p.atSite j) at e
  have test := congrArg (fun w : Plane => w 0) e
  simp [u,Ne.symm ne] at test

theorem frame_chart (p : Frame D L) (q : Frame D M)
    (left : Mod.Valid a U x c C L) (right : Mod.Valid a U x c C M)
    (hs : Covers D f s p.base) (hv : Covers D f v q.base) (ht : 0 < t)
    (top n : ℕ) (z : Sample (Mod.dim L) (Mod.dim M)) :
    let P := left.chart top n ht (Mod.embed s)
    let Q := right.chart top n ht (Mod.embed v)
    let T := difference p q z
    (fun i => W P Q (coord D f i) z) = components D T ∧
      (fun i => drive P Q (coord D f i) 0 z) =
        (fun j => p.readForce a U x t top n z.1 j - q.readForce a U x t top n z.2 j) ∧
      ∀ S ⊆ D, ∀ r : ℝ, 1 ≤ √(2*t)*r →
        (region S f).total P Q r (√(2*t)) z =
          Swap.Str.gradient S T + weight r (√(2*t))*Swap.Str.mass₂ S T := by
  intro P Q T
  have agree (j) (hj : j ∈ D) : field f (gap P Q z) j = T j := by
    ext l
    rw [field_apply,gap_eval]
    simp only [P,Q,Cpl.W,Couple.delta,Mod.Valid.chart,Mod.axis_value,cover_at p hs j hj,
      cover_at q hv j hj,T,difference,PiLp.sub_apply]
  refine ⟨?_,?_,?_⟩
  · funext i
    rw [coord,← gap_eval,← field_apply,agree _ (slot_mem D i)]
    rfl
  · funext i
    have hi := slot_mem D i
    simp only [drive,P,Q,Mod.Valid.chart,coord,axis_atom,cover_at p hs _ hi,
      cover_at q hv _ hi,sub_zero,Frame.readForce,Frame.basis,Frame.site]
  intro S sub r hr
  rw [box_totals S f P Q z hr]
  congr 1
  · refine sum_congr rfl fun e he => ?_
    obtain ⟨mem,tip⟩ := mem_filter.mp he
    rw [agree _ (sub tip),agree _ (sub (mem_product.mp mem).1)]
  · congr 1
    exact sum_congr rfl fun j hj => by rw [agree j (sub hj)]

end Orient.Vib.Block
