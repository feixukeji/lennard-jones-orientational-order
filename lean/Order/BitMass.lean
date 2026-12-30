import Orient.Rec.Colours
import Order.Coding

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec

abbrev Paint (b : Record) (n : ℕ) := b.Label × Fin n → Bool

def colourAt {b : Record} {n : ℕ} (σ : Paint b n) (u : b.Label) : Bits :=
  (univ.filter fun k => σ (u,k)).image Fin.val

def paintRecord (b : Record) {n : ℕ} (p : Period) (x : b.Space) (σ : Paint b n) : Cloud :=
  univ.image fun u => (p.wrap (b.pos x u),colourAt σ u)

lemma record_law {r : Run} {j : ℕ} {p : Period} {b : Record} {x : b.Space}
    (gates : Gates r j) (hp : r.a.minL j ≤ p.L) (he : 0 < r.a.η)
    (inj : Function.Injective (fun u => p.wrap (b.pos x u)))
    (sep : separated p r.a.η (b.placed p x)) (σ : Paint b (r.a.topBit j+1)) :
    let Y := b.placed p x
    let t := fun i : b.Label × Fin (r.a.topBit j+1) =>
      r.gate p Y (p.wrap (b.pos x i.1)) i.2.val * (1-r.survival p Y (p.wrap (b.pos x i.1)) i.2.val)
    let X := paintRecord b p x σ
    (∀ i, t i ∈ Set.Icc (0:ℝ) 1) ∧ r.bits j p X X = bitLaw t σ := by
  intro Y t X
  have placed : Y = univ.image (b.particle p x) := Record.placed_eq p x
  have ok : r.sectorOK j p Y := by
    refine ⟨sep,?_⟩
    rw [placed]
    intro z hz
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact ⟨(p.wrap_spec (b.pos x u)).1,fun _ hk => (notMem_empty _ hk).elim⟩
  let label (u : b.Label) : ↥Y :=
    ⟨b.particle p x u,by rw [placed]; exact mem_image_of_mem _ (mem_univ u)⟩
  have bij : Function.Bijective label := by
    constructor
    · intro u v h
      exact inj (congrArg (fun z : ↥Y => z.val.1) h)
    · rintro ⟨z,hz⟩
      rw [placed] at hz
      obtain ⟨u,_,eq⟩ := mem_image.mp hz
      exact ⟨u,Subtype.ext eq⟩
  let e := Equiv.ofBijective label bij
  let τ : BitIndex Y (r.a.topBit j+1) → Bool := fun i => σ (e.symm i.1,i.2)
  have val (u : b.Label) : (e u).val = b.particle p x u := rfl
  have same : coloured Y τ = X := by
    rw [coloured,← image_univ_equiv e,image_image]
    simp only [Function.comp_def,paint,τ,Equiv.symm_apply_apply,val,Record.particle,
      X,paintRecord,colourAt]
  constructor
  · intro i
    exact chance_bounds ok gates hp (e i.1,i.2)
  rw [← same,painted_law ok gates hp he,bitLaw,bitLaw]
  symm
  refine Fintype.prod_equiv (Equiv.prodCongr e (Equiv.refl _)) _ _ ?_
  rintro ⟨u,k⟩
  change prob t (u,k) (σ (u,k)) = prob (chance r p Y) (e u,k) (σ (e.symm (e u),k))
  simp only [Equiv.symm_apply_apply,prob,chance,t,val,Record.particle]

end Orient.Rec
