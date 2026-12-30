import Order.BitMass
import Order.MeanGeometry

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec

variable {b : Record} {p : Period} {r : Run} {B : Book} {j : ℕ} {γ : ℝ}

def colours (B : Book) (r : Run) (γ : ℝ) (j : ℕ) (p : Period) (b : Record) (x : b.Space) :=
  univ.filter fun σ : Paint b (r.a.topBit j+1) =>
    r.admissible j p (paintRecord b p x σ) ∧
    B.encode γ j p (paintRecord b p x σ) = {b with lift := x}

lemma paint_zero {n : ℕ} (σ : Paint b n) (x : b.Space) :
    (paintRecord b p x σ).image (fun z => (z.1,(∅:Bits))) = b.placed p x := by
  rw [paintRecord,image_image,Record.placed_eq]
  rfl

theorem colour_geometry (enc : Encoding r j B) (lo : 0 < γ) (hi : γ < 1) (he : 0 < r.a.η)
    {x : b.Space} (mem : x ∈ B.piece r γ j p b) :
    Function.Injective (fun u => p.wrap (b.pos x u)) ∧ separated p r.a.η (b.placed p x) ∧
    ∀ X, r.admissible j p X → B.encode γ j p X = {b with lift := x} →
      ∃ σ ∈ colours B r γ j p b x, paintRecord b p x σ = X := by
  have info (X : Cloud) (hx : r.admissible j p X)
      (eq : B.encode γ j p X = {b with lift := x}) :
      b.fixed+b.free = X.card ∧ b.placed p x = X.image (fun z => (z.1,(∅:Bits))) := by
    have h := (enc γ lo hi p).2 X hx
    rw [eq] at h
    obtain ⟨_,_,_,_,_,size,placed,_⟩ := h
    exact ⟨size,placed⟩
  obtain ⟨Y,hy,ey⟩ := mem
  obtain ⟨size,placed⟩ := info Y hy ey
  have card : (b.placed p x).card = b.fixed+b.free := by
    rw [placed,size]
    exact card_image_of_injOn fun _ ha _ hb e => fst_inj he hy.2.2.2.2 ha hb (Prod.mk.inj e).1
  refine ⟨fun _ _ e => Record.injective_of_card card (Prod.ext e rfl),?_,?_⟩
  · rw [placed]
    intro u hu v hv ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    exact hy.2.2.2.2 a ha c hc (fun e => ne (congrArg (fun z => (z.1,(∅:Bits))) e))
  intro X hx eq
  have erased := (info X hx eq).2
  have source (u : b.Label) : ∃ z ∈ X, z.1 = p.wrap (b.pos x u) := by
    have hu : b.particle p x u ∈ b.placed p x := by
      rw [Record.placed_eq]
      exact mem_image_of_mem _ (mem_univ u)
    rw [erased] at hu
    obtain ⟨z,hz,e⟩ := mem_image.mp hu
    exact ⟨z,hz,congrArg Prod.fst e⟩
  choose a ha pos using source
  let σ : Paint b (r.a.topBit j+1) := fun t => decide (t.2.val ∈ (a t.1).2)
  have bits (u : b.Label) : colourAt σ u = (a u).2 := by
    ext k
    simp only [colourAt,mem_image,mem_filter,mem_univ,true_and,σ,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    intro hk
    exact ⟨⟨k,Nat.lt_succ_of_le ((hx.2.2.2.1 _ (ha u)).2 k hk)⟩,hk,rfl⟩
  have same : paintRecord b p x σ = X := by
    have atLabel (u : b.Label) : (p.wrap (b.pos x u),colourAt σ u) = a u :=
      Prod.ext (pos u).symm (bits u)
    simp only [paintRecord,atLabel]
    ext z
    constructor
    · intro hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hz
      exact ha u
    intro hz
    have h : (z.1,(∅:Bits)) ∈ b.placed p x := by
      rw [erased]
      exact mem_image_of_mem _ hz
    rw [Record.placed_eq] at h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    exact mem_image.mpr ⟨u,hu,fst_inj he hx.2.2.2.2 (ha u) hz
      ((pos u).trans (congrArg Prod.fst e))⟩
  refine ⟨σ,mem_filter.mpr ⟨mem_univ _,?_⟩,same⟩
  rw [same]
  exact ⟨hx,eq⟩

end Orient.Rec
