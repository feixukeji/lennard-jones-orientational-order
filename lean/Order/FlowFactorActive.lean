import Order.FlowFactorRegular
import Order.FlowFactorMixed

/-! The retained coordinates at each vertex are the original retained
coordinates with the same far deletions. The charge at this very vertex
therefore pays for the common coefficient with its own energy exponent. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow.Factor
open Concrete Swap.Jet Thin SectorSpace

variable {r : Run} {j k : ℕ} {p : Period} {z : Plane} {t K : ℝ}
  {x : Args k} {σ : Fin k → Bits} {I J F : Finset (Fin k)} {i : Index} {A : Cloud}
  {l b : List (Op k)} {B : Finset (Fin k)} {q : Sample (r.a.topBit j+1)}

lemma vertex_sites (inj : Function.Injective (p.wrap ∘ x)) (sub : J ⊆ I)
    (del : sites p σ x (I \ J) = i.1) (F B : Finset (Fin k)) :
    sites p σ x (vertex I F B) \ i.1 = sites p σ x (vertex J F B) := by
  have tags : Function.Injective (fun m => (p.wrap (x m),σ m)) :=
    fun _ _ e => inj (congrArg Prod.fst e)
  have e : vertex I F B \ (I \ J) = vertex J F B := by
    ext m
    simp only [vertex,Finset.mem_sdiff]
    have := @sub m
    tauto
  rw [← del,sites,sites,← Finset.image_sdiff _ _ tags,e]
  rfl

lemma vertex_deletions (hI : Finset.univ \ I ⊆ deletions l) (hF : F ⊆ deletions l)
    (B : Finset (Fin k)) : Finset.univ \ vertex I F B ⊆ deletions l := by
  intro m hm
  obtain ⟨hu,out⟩ := Finset.mem_sdiff.mp hm
  by_cases hi : m ∈ I
  · exact hF (Finset.mem_sdiff.mp (Classical.byContradiction fun h =>
      out (Finset.mem_sdiff.mpr ⟨hi,h⟩) : m ∈ F \ B)).1
  exact hI (Finset.mem_sdiff.mpr ⟨hu,hi⟩)

lemma face_value (h : Action.coefficientControl r j p K) (η : 0 < r.a.η)
    (hx : x ∈ domain r p k) (col : coloured r j σ)
    (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1)
    (fit : fits r j (sites p σ x I) i) (kept : sites p σ x I \ i.1 = sites p σ x J)
    (q : Sample (r.a.topBit j+1)) :
    let H := ActionMeasure.energy r p (r.flow j t)
    ∀ᶠ y in 𝓝 x, term r j p t x σ i (z,q) y I = coeffAt r j p t x σ i z (cloud q) I y *
      Real.exp (H (sites p σ y J ∪ cloud q) - H (sites p σ y I)) := by
  intro H
  let Y := sites p σ x I
  let f : r.labels j (Y \ i.1) := ⟨_,fit.2⟩
  have e := Finset.sdiff_union_of_subset fit.1
  have ok : r.sectorOK j p (Y \ i.1 ∪ i.1) := by
    rw [e]
    exact sites_ok hx col I
  have inj := SectorPartials.distinct η hx
  have lim : Tendsto (SectorPartials.record p x) (𝓝 x) (𝓝 (id : Map)) := by
    rw [← record_self p x]
    exact (SectorPartials.record_cont p x).tendsto _
  filter_upwards [lim.eventually (motion_eq h η ok Finset.sdiff_disjoint f ht hz q)] with y he
  simp only [term,entry,coeffAt,ite_eq_left fit]
  refine he.trans ?_
  refine congrArg (r.coeff j p z t (Y \ i.1) i.1 f.val (cloud q)
    (SectorPartials.record p x y) * ·) ?_
  unfold exponent
  rw [e,kept,sites_move inj,sites_move inj]

lemma common_value (h : Action.coefficientControl r j p K) (η : 0 < r.a.η)
    (hx : x ∈ domain r p k) (col : coloured r j σ)
    (hz : z ∈ p.domain) (ht : t ∈ Icc (0:ℝ) 1)
    (sub : J ⊆ I) (del : sites p σ x (I \ J) = i.1)
    (same : ∀ B, coeffAt r j p t x σ i z (cloud q) (vertex I F B) =ᶠ[𝓝 x]
      coeffAt r j p t x σ i z (cloud q) I)
    (active : coeffAt r j p t x σ i z (cloud q) I x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ B, cutTerm r j p t x σ i (z,q) I F y B =
      coeffAt r j p t x σ i z (cloud q) I y * Real.exp (changeLog r j p t σ I J F (cloud q) y B) := by
  refine eventually_all.mpr fun B => ?_
  have fit := fit_of_active ((same B).eq_of_nhds.trans_ne active)
  have kept := vertex_sites (SectorPartials.distinct η hx) sub del F B
  filter_upwards [face_value h η hx col hz ht fit kept q,same B] with y e g
  exact e.trans (congrArg (· * Real.exp (changeLog r j p t σ I J F (cloud q) y B)) g)

lemma near_word (inj : Function.Injective (p.wrap ∘ x))
    (drop : ∀ m, outer r j p z x m →
      coeffAt r j p t x σ i z A (I.erase m) =ᶠ[𝓝 x] coeffAt r j p t x σ i z A I)
    (on' : mixed b (fun y _ => coeffAt r j p t x σ i z A I y) x B ≠ 0) :
    ∀ o ∈ b, ¬ outer r j p z x o.1 ∧ o.2 ≠ none := by
  intro o ho
  refine ⟨fun far => on' ?_,only_partials on' o ho⟩
  rw [scalar_congr (drop o.1 far).symm b B]
  exact missing (m := o.1) (fun _ v => Far.skips inj (Finset.notMem_erase _ _) v)
    ⟨o,ho,rfl⟩ x B

lemma vertex_cover (inj : Function.Injective (p.wrap ∘ x))
    (hI : Finset.univ \ I ⊆ deletions l) (hF : F ⊆ deletions l)
    (sub : J ⊆ I) (del : sites p σ x (I \ J) = i.1)
    (same : ∀ D, coeffAt r j p t x σ i z A (vertex I F D) =ᶠ[𝓝 x] coeffAt r j p t x σ i z A I)
    (active : coeffAt r j p t x σ i z A I x ≠ 0)
    (sb : b.Sublist l) (pure : ∀ o ∈ b, o.2 ≠ none) (B D : Finset (Fin k)) :
    |mixed b (fun y _ => coeffAt r j p t x σ i z A I y) x B| *
      Real.exp (changeLog r j p t σ I J F A x D) ≤ cover r j p t z x σ l i A := by
  let Y := sites p σ x (vertex I F D)
  have fit : fits r j Y i := fit_of_active ((same D).eq_of_nhds.trans_ne active)
  let G := r.coeff j p z t (Y \ i.1) i.1 i.2 A
  have e : coeffAt r j p t x σ i z A (vertex I F D) =
      fun y => G (SectorPartials.record p x y) := funext fun _ => ite_eq_left fit
  refine le_trans (le_of_eq ?_) (charge_le_cover r j p t z x σ i A
    (vertex_deletions hI hF D) sb)
  rw [scalar_congr (same D).symm b B,e,record_word inj pure G x B,record_self]
  have kept := vertex_sites inj sub del F D
  rw [charge,ite_eq_left fit]
  simp only [G,Y,kept,changeLog]

end Orient.Evo.Flow.Factor
