import Order.ColourWeight
import Order.WordRegion

/-! Fixed and free coordinates for the sector of a word. The word
fixes both dimensions. The selections are read from one realization
at the given pins; they are not additional integration variables. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

abbrev layoutRecord (b : Record) (z : b.Label → Plane) (s : Finset (Fin b.fixed × ℕ)) : Record :=
  ⟨b.word,univ.image (z ∘ Sum.inl),b.fixed,b.free,z ∘ Sum.inl,z ∘ Sum.inr,
    s.image (fun t => (z (Sum.inl t.1),t.2))⟩

def placeLabels (p : Period) (b : Record) {n : ℕ} (z : b.Label → Plane) (σ : Paint b n) :=
  univ.image fun i => (p.wrap (z i),colourAt σ i)

def gives (r : Run) (j : ℕ) (p : Period) (γ : ℝ) (b : Record)
    (z : b.Label → Plane) (σ : Paint b (r.a.topBit j+1)) :=
  let X := placeLabels p b z σ
  r.admissible j p X ∧ ∃ tags, encode r γ j p X = layoutRecord b z tags

def recordDensity (r : Run) (j : ℕ) (p : Period) (γ : ℝ) (b : Record) (z : b.Label → Plane) :=
  ∑ σ : Paint b (r.a.topBit j+1), if gives r j p γ b z σ then
    ENNReal.ofReal (r.W j p (placeLabels p b z σ)) else 0

variable {r : Run} {j : ℕ} {p : Period} {γ : ℝ} {b : Record} {B : Book}

lemma layout_exists {c : Record} (hw : b.word = c.word) (hk : b.fixed = c.fixed)
    (hm : b.free = c.free) (fixed : c.K = univ.image c.pin)
    (sel : ∀ t ∈ c.selected, t.1 ∈ c.K) :
    ∃ (z : b.Label → Plane) (s : Finset (Fin b.fixed × ℕ)), c = layoutRecord b z s := by
  cases b with | mk w K k m a x S =>
  cases c with | mk w' K' k' m' a' x' S' =>
  dsimp only at hw hk hm fixed sel
  subst w' k' m'
  rw [fixed] at sel ⊢
  let z : Fin k ⊕ Fin m → Plane := Sum.elim a' x'
  have pick (t : ↥S') : ∃ i, a' i = t.val.1 := by
    obtain ⟨i,_,h⟩ := mem_image.mp (sel _ t.property)
    exact ⟨i,h⟩
  choose f hf using pick
  refine ⟨z,univ.image (fun t : ↥S' => (f t,t.val.2)),?_⟩
  have tag : (univ.image (fun t : ↥S' => (f t,t.val.2))).image
      (fun t => (a' t.1,t.2)) = S' := by
    rw [image_image]
    ext t
    simp [Function.comp_def,hf]
  exact congrArg (fun u => (⟨w,univ.image a',k,m,a',x',u⟩ : Record)) tag.symm

lemma layout_pin {Y : Cloud} {z : b.Label → Plane} {tags}
    (eq : encode r γ j p Y = layoutRecord b z tags) :
    ∃ h : (fixed r j p Y).card = b.fixed, ∀ i, z (Sum.inl (i.cast h)) =
      pin p (r.a.M j) (fixed r j p Y) i := by
  have pin_cast (c d : Record) (e : c = d) :
      ∃ h : c.fixed = d.fixed, ∀ i, d.pin (i.cast h) = c.pin i := by
    subst d
    exact ⟨rfl,fun _ => rfl⟩
  exact pin_cast _ _ eq

lemma layout_cloud {n : ℕ} (z : b.Label → Plane) (s : Finset (Fin b.fixed × ℕ)) (σ : Paint b n) :
    paintRecord (layoutRecord b z s) p (z ∘ Sum.inr) σ = placeLabels p b z σ := by
  refine image_congr fun u _ => ?_
  cases u <;> rfl

lemma layout_section (enc : Encoding r j B) (eq : B.encode = encode r) (lo : 0 < γ) (hi : γ < 1)
    {z : b.Label → Plane} {s : Finset (Fin b.fixed × ℕ)} {X : Cloud}
    (adm : r.admissible j p X) (record : encode r γ j p X = layoutRecord b z s)
    (x : b.Space) :
    let c := layoutRecord b z s
    recordDensity r j p γ b (Sum.elim (z ∘ Sum.inl) x) =
      ENNReal.ofReal (colourWeight B r γ j p c x) := by
  intro c
  let u : b.Label → Plane := Sum.elim (z ∘ Sum.inl) x
  have same (σ : Paint b (r.a.topBit j+1)) :
      placeLabels p b u σ = paintRecord c p x σ := by
    refine image_congr fun t _ => ?_
    cases t <;> rfl
  have test (σ : Paint b (r.a.topBit j+1)) :
      gives r j p γ b u σ ↔ σ ∈ colours B r γ j p c x := by
    let Y := placeLabels p b u σ
    change gives r j p γ b u σ ↔ σ ∈ univ.filter (fun τ : Paint b (r.a.topBit j+1) =>
      r.admissible j p (paintRecord c p x τ) ∧
        B.encode γ j p (paintRecord c p x τ) = {c with lift := x})
    simp only [mem_filter,mem_univ,true_and,← same,eq]
    unfold gives
    dsimp only
    refine and_congr_right fun h => ⟨?_,fun a => ⟨s,a⟩⟩
    rintro ⟨t,e⟩
    have data := (enc γ lo hi p).2 X adm
    rw [eq,record] at data
    have rel := data.2.2.2.2.2.2.2.1 Y h
    rw [show encode r γ j p Y = _ from e] at rel
    have equal := (rel ⟨[],List.append_nil _⟩).2.2 rfl
    rw [e]
    exact congrArg (fun d : Record => (⟨d.word,d.K,d.fixed,b.free,d.pin,x,d.selected⟩ : Record))
      equal.symm
  have nn (σ) (h : σ ∈ colours B r γ j p c x) :
      0 ≤ r.W j p (paintRecord c p x σ) := (mem_filter.mp h).2.1.2.2.1.le
  unfold colourWeight
  rw [ENNReal.ofReal_sum_of_nonneg nn]
  change (∑ σ : Paint b (r.a.topBit j+1), if gives r j p γ b u σ then
    ENNReal.ofReal (r.W j p (placeLabels p b u σ)) else 0) = _
  simp only [test,same,← sum_filter,filter_mem_eq_inter,univ_inter]
  rfl

end Orient.Rec
