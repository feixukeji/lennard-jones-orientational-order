import Order.SeamOutput
import Orient.Swap.Loc.Embedding
import Order.StripRefillWalls

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

theorem first_refill {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    {A : Cloud} {F Z : Patch}
    (c : End.Context a U j p q ν) (rs : RefillScale a)
    (sc : SpokeScale a) (sw : SpokeScale (wider a))
    (old : 0 < (run a U).old j p ν A)
    (src : Source a j (run a U).spacing p ν A F)
    (fit : fitField a j ((run a U).spacing j) false false Z)
    (outer : ∀ v, 9*a.R j ≤ 2*rad v → rad v < 5*a.R j →
      physical a j ((run a U).spacing j) p ν Z v = F v)
    (mid : middleStrict a j Z)
    (inner : ∀ v, 2*rad v < 3*a.R j → ∀ k ≤ a.topBit j, ∀ z ∈ scaled a Z v k, z < 1) :
    let r := run a U
    let e := outputSeam r j p q ν false false ∅ Z
    e ∈ r.seams j p ν ∧ (∀ x ∈ e.physical, x.1 ∈ polygon a j p ν ∧ x.2 = ∅) ∧
      ∃ Y ∈ completions a j p ν e.physical false, refillTerm a r.spacing j p ν e.physical Y = 1 ∧
        ∀ v, rad v < 5*a.R j → Y v = physical a j (r.spacing j) p ν Z v := by
  intro r e
  obtain ⟨Y,h,eq⟩ := Prescribed.splice src c.cold fit outer
  have cloud : e.physical = (supplied (a.R j) false false).image
      (fun v => (p.wrap (physical a j (r.spacing j) p ν Z v),∅)) := by
    simp only [e,outputSeam,Bool.false_eq_true,↓reduceIte,End.down,Run.move,End.sites,
      image_image,image_empty,union_empty,id_eq,Function.comp_def,show r.a = a from rfl]
  obtain ⟨sew,ins⟩ := h.sew fit eq cloud
  have good := h.pad_completion ins
  have unit := h.pad_unit ins
  have refill : r.refill j p ν e.physical = 1 :=
    (refill_eq sc c.valid c.Rpos (spacing_range c.valid c.spaced le_rfl) good
      (unit.trans_ne one_ne_zero)).trans unit
  have pos := h.gamma_pos c rs sw old ins eq mid inner
  refine ⟨⟨sew,rfl,?_⟩,fun x hx => ⟨good.2.2.2.1 x hx,(ins.all x hx).2.1⟩,
    pad (a.R j) Y,good,unit,fun v hv => ?_⟩
  · change 0 < r.gamma j p ν e.physical ∧ r.refill j p ν e.physical = 1
    exact ⟨pos,refill⟩
  exact (pad_eq (refill_patch.mpr (by omega))).trans (eq v hv)

end Orient.Swap.Str
