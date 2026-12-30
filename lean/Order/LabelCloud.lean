import Order.RecordCoordinates

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical ENNReal
namespace Orient.Rec
open Concrete Code

def labelledCloud {n m : ℕ} (x : Fin n → Plane) (τ : Fin n → Fin m → Bool) :=
  Fibre.cloud (fun i => (univ.filter (fun k => τ i k)).image Fin.val) x

def transportPaint {b : Record} {n m : ℕ} (e : b.Label ≃ Fin n) :
    (Fin n → Fin m → Bool) ≃ Paint b m where
  toFun τ a := τ (e a.1) a.2
  invFun σ i k := σ (e.symm i,k)
  left_inv τ := by funext i k; simp
  right_inv σ := by funext a; simp

lemma label_image {b : Record} {n m : ℕ} (e : b.Label ≃ Fin n)
    (p : Period) (x : Fin n → Plane) (τ : Fin n → Fin m → Bool)
    (central : ∀ i, x i ∈ p.domain) (v : b.Label → Lattice) :
    placeLabels p b (fun i => x (e i) + p.shift (v i)) (transportPaint e τ) =
      labelledCloud x τ := by
  rw [labelledCloud,Fibre.cloud,← image_univ_equiv e,image_image]
  refine image_congr fun i _ => ?_
  exact Prod.ext (p.wrap_shift (central _) _) rfl

lemma label_bijection {b : Record} {n m : ℕ} {p : Period} {x : Fin n → Plane}
    {τ : Fin n → Fin m → Bool} (inj : Function.Injective x)
    (z : b.Label → Plane) {s : Finset (Fin b.fixed × ℕ)}
    (count : b.fixed+b.free = n)
    (placed : (layoutRecord b z s).placed p (z ∘ Sum.inr) =
      (labelledCloud x τ).image (fun a => (a.1,(∅:Bits)))) :
    ∃ (e : b.Label ≃ Fin n) (v : b.Label → Lattice), ∀ i, z i = x (e i) + p.shift (v i) := by
  have same : univ.image (fun i => p.wrap (z i)) = univ.image x := by
    have eq := congrArg (Finset.image Prod.fst) placed
    rw [Record.placed_eq,image_image,image_image,labelledCloud,Fibre.cloud,image_image] at eq
    refine Eq.trans (b := univ.image (Prod.fst ∘ (layoutRecord b z s).particle p (z ∘ Sum.inr)))
      ?_ eq
    exact image_congr fun i _ => by cases i <;> rfl
  have bij : Function.Injective (fun i => p.wrap (z i)) := by
    apply Set.injOn_univ.mp
    rw [← coe_univ]
    apply card_image_iff.mp
    rw [same,card_image_of_injective _ inj,card_univ,card_univ,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,count]
  have pick (i) : ∃ j, x j = p.wrap (z i) := by
    have mem := mem_image_of_mem (fun i => p.wrap (z i)) (mem_univ i)
    rw [same] at mem
    obtain ⟨j,_,eq⟩ := mem_image.mp mem
    exact ⟨j,eq⟩
  choose f hf using pick
  have bF : Function.Bijective f := by
    refine ⟨fun i k h => bij ((hf i).symm.trans ((congrArg x h).trans (hf k))),?_⟩
    intro j
    have mem := mem_image_of_mem x (mem_univ j)
    rw [← same] at mem
    obtain ⟨i,_,eq⟩ := mem_image.mp mem
    exact ⟨i,inj ((hf i).trans eq)⟩
  choose v hv using fun i => (p.wrap_spec (z i)).2
  exact ⟨Equiv.ofBijective f bF,v,fun i => (hv i).trans
    (congrArg (· + p.shift (v i)) (hf i).symm)⟩

variable {r : Run} {j : ℕ} {p : Period} {γ : ℝ} {X : Cloud} {n : ℕ}

theorem label_chart (he : 0 < r.a.η) (atlas : ∀ Y, r.admissible j p Y → AtlasOK r j p Y)
    (hx : r.admissible j p X) (size : X.card = n)
    (x : Fin n → Plane) (inj : Function.Injective x)
    (τ : Fin n → Fin (r.a.topBit j+1) → Bool)
    (hy : r.admissible j p (labelledCloud x τ))
    (w : word r γ j p X = word r γ j p (labelledCloud x τ)) :
    let b := encode r γ j p X
    ∃ (e : b.Label ≃ Fin n) (v : b.Label → Lattice) (s : Finset (Fin b.fixed × ℕ)),
      encode r γ j p (labelledCloud x τ) =
        layoutRecord b (fun i => x (e i) + p.shift (v i)) s := by
  intro b
  let Y := labelledCloud x τ
  let c := encode r γ j p Y
  obtain ⟨hk,hm⟩ := word_sizes hx hy (atlas X hx) (atlas Y hy) w
  have fixed : c.K = univ.image c.pin := (pins ..).symm
  obtain ⟨z,s,layout⟩ := layout_exists (b := b) (c := c) w hk hm fixed
    (fun t ht => ((selections_ok hy).2.1 t ht).1)
  have count : b.fixed+b.free = n := (decode_cloud hx he (atlas X hx)).1.trans size
  have placed : c.placed p c.lift = Y.image (fun a => (a.1,(∅:Bits))) :=
    (decode_cloud hy he (atlas Y hy)).2
  rw [layout] at placed
  obtain ⟨e,v,h⟩ := label_bijection (s := s) inj z count placed
  exact ⟨e,v,s,layout.trans (congrArg (fun u => layoutRecord b u s) (funext h))⟩

end Orient.Rec
