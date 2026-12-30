import Order.VolumeRatesDefs

/-! Move both views to their representative centres. Preliminary totals
are compared on the common plane cloud before restricting its colours. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Volume.Rates
open Concrete Swap.End

def Select (a : Params) (U : Correction) (j : ℕ) (p q : Period) :=
  ∀ (e : Plane ≃ᵢ Plane) (b : Bool), handed e b → ∀ z : Plane, ∀ C A : Cloud,
    Placed p z (C ∪ A) → Placed q (e z) (act e (C ∪ A)) →
    ∀ f ∈ labels a j C, ∀ o : Bool,
      Concrete.weight a (run a U).spacing j p (Volume.view a j p z C f) (down p A) o =
        Concrete.weight a (run a U).spacing j q (Volume.view a j q (e z) (act e C)
          (twist a j e b f)) (down q (act e A)) o

structure Data (a : Params) (U : Correction) (j : ℕ) (p q : Period) : Prop where
  left : FlowLocal.Data a U j p
  right : FlowLocal.Data a U j q
  input : (run a U).Input j
  select : ∀ i ≤ j, Select a U i p q

variable {a : Params} {U : Correction} {j i : ℕ} {p q : Period} {z : Plane}
  {X C D A : Cloud} {e : Plane ≃ᵢ Plane} {b : Bool} {f : Patch}

lemma data_event (w : Window) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
    ∀ j, (run a U).Input j → ∀ p q : Period, a.radius j ≤ p.L → a.radius j ≤ q.L →
    Data a U j p q := by
  filter_upwards [selection_image w,Vib.free_uniform w,Swap.local_scale w,Swap.fill_size w,
    FlowLocal.scales w] with a sel free sc fill scale
  intro n v c U hu j hi p q hp hq
  have sp := (free n v c U hu j hi).2
  have localData (s : Period) (hs : a.radius j ≤ s.L) : FlowLocal.Data a U j s :=
    ⟨n,v,c,sc,sp,fill n v U j sp,scale.1,
      (mul_le_mul_of_nonneg_right scale.2 (Nat.cast_nonneg _)).trans hs⟩
  refine ⟨localData p hp,localData q hq,hi,fun i ij => ?_⟩
  have input : (run a U).Input i :=
    ⟨fun k h => hi.1 k (h.trans ij),fun k h => hi.2 k (h.trans_le ij)⟩
  have le : a.R i ≤ a.R j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := n.base; omega) ij)
  have lp : 0 ≤ a.Lstar := by linarith only [sc.2.2.2.1,Swap.K_large a]
  have bound : a.radius i ≤ a.radius j := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) lp
  exact sel n v c U hu i input (free n v c U hu i input).2 p q (bound.trans hp) (bound.trans hq)

lemma fit_sub (h : fitsAt p z X) (s : C ⊆ X) : fitsAt p z C := fun _ m => h _ (s m)

lemma placed (hz : z ∈ p.domain) (r : room p z X) : Placed p z X :=
  ⟨hz,Aligned.small r⟩

lemma weight_fold (sel : Select a U i p q) (he : handed e b)
    (hp : fitsAt p z (C ∪ A)) (hq : fitsAt q z (C ∪ A)) (hf : f ∈ labels a i C) (o : Bool) :
    let l := (run a U).spacing
    Concrete.weight a l i p (channelAt a i p z C f) (down p A) o =
      Concrete.weight a l i q (channelAt a i q (e z) (act e C) (twist a i e b f))
        (down q (act e A)) o := by
  intro l
  let s := Aligned.shift p z
  let E := Aligned.compare p q z e
  have left : Placed p (p.fold z) (act s C ∪ act s A) := by
    rw [← act_union]
    exact Aligned.place hp
  have right : Placed q (E (p.fold z)) (act E (act s C ∪ act s A)) := by
    unfold E s
    rw [← act_union,Aligned.centre,Aligned.compare_act]
    exact Aligned.place ((Aligned.fit_act e).mpr hq)
  have eq := sel E b (Aligned.orientation p q z he) _ _ _ left right _
    (twist_label s false hf) o
  simp only [Volume.view,E,s,Aligned.centre,Aligned.compare_act,Aligned.down_shift,
    Aligned.label_compare,Aligned.label_shift] at eq
  exact eq

lemma total_fold (sel : Select a U i p q) (he : handed e b)
    (hp : fitsAt p z X) (hq : fitsAt q z X) :
    let l := (run a U).spacing
    Concrete.total a l i p (p.fold z) (down p X) =
      Concrete.total a l i q (q.fold (e z)) (down q (act e X)) := by
  intro l
  have eq : (act e X).powerset = X.powerset.image (act e) := Finset.powerset_image
  have inj : InjOn (act e) ↑X.powerset :=
    Finset.image_injOn_powerset_of_injOn (point_inj e).injOn
  rw [Aligned.unshift_total hp,Aligned.unshift_total ((Aligned.fit_act e).mpr hq),
    eq,Finset.sum_image inj]
  refine Finset.sum_congr rfl fun A ha => ?_
  rw [← Aligned.act_diff,← (twist_equiv a i e b (X \ A)).tsum_eq]
  have same := Finset.sdiff_union_of_subset (Finset.mem_powerset.mp ha)
  exact tsum_congr fun f => weight_fold sel he (C := X \ A) (A := A)
    (by rwa [same]) (by rwa [same]) f.property true

lemma prelim_fold (d : Data a U j p q) (ij : i ≤ j) (he : handed e b)
    (hp : fitsAt p z X) (hq : fitsAt q z X) :
    let r := run a U
    r.prelim i p (p.fold z) (down p X) = r.prelim i q (q.fold (e z)) (down q (act e X)) := by
  intro r
  let k := a.topBit i
  have keep {s : Period} (h : fitsAt s z X) : fitsAt s z (keepBits k X) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact h y hy
  have eq : keepBits k (act e X) = act e (keepBits k X) := by
    simp only [keepBits,act,Finset.image_image,Function.comp_def]
  change Concrete.total a r.spacing i p (p.fold z) (keepBits k (down p X)) =
    Concrete.total a r.spacing i q (q.fold (e z)) (keepBits k (down q (act e X)))
  rw [RateCloud.keep_down,RateCloud.keep_down,eq]
  exact total_fold (d.select i ij) he (keep hp) (keep hq)

lemma old_eq (d : Data a U j p q) (he : handed e b) (hp : Placed p z (C ∪ A))
    (hq : Placed q (e z) (act e (C ∪ A))) (hf : f ∈ labels a j C) :
    let r := run a U
    r.old j p (Volume.view a j p z C f) (down p A) =
      r.old j q (Volume.view a j q (e z) (act e C) (twist a j e b f)) (down q (act e A)) := by
  intro r
  have pre := prelim_fold d le_rfl he (X := C ∪ A) hp.2 ((Aligned.fit_act e).mp hq.2)
  rw [p.fold_id hp.1,q.fold_id hq.1,act_union,down_union,down_union] at pre
  exact congrArg₂ (· / ·) (d.select j le_rfl e b he z C A hp hq f hf true)
    (congrArg (1 + ·) pre)

end Orient.Evo.Volume.Rates
