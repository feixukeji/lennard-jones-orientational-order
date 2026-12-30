import Orient.Rec.Fibre.ChartEvents
import Orient.Rec.Fibre.Tests
import Orient.Rec.Fibre.FiniteChoice

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω : Type} [MeasurableSpace Ω] {X : Ω → Patch} {s : ℕ}

lemma columnsM {f g : Ω → Plane} (h : Measurable f) (k : Measurable g) :
    Measurable fun u => columns (f u) (g u) :=
  h.prodMk (((k.const_smul (2:ℝ)).sub h).const_smul (Real.sqrt 3)⁻¹)

lemma frobM {f : Ω → Plane × Plane} (h : Measurable f) : Measurable fun u => frob (f u) :=
  ((h.fst.norm.pow_const 2).add (h.snd.norm.pow_const 2)).sqrt

lemma smulM {f : Ω → Plane × Plane} (c : ℝ) (h : Measurable f) :
    Measurable fun u => c • f u := h.const_smul c

lemma gradM (m : PatchM X) (s : ℕ) (v : Lattice) :
    Measurable fun u => grad (X u) s v := by
  unfold grad
  apply smulM
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  unfold Concrete.cell
  apply smulM
  exact columnsM (((m _).sub (m _)).add ((m _).sub (m _)))
    (((m _).sub (m _)).add ((m _).sub (m _)))

lemma testM (m : PatchM X) {f} (hf : f ∈ tests s) : Measurable fun u => f (X u) := by
  change f ∈ (List.finRange 6).flatMap (row s) at hf
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hf
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hk
  have t : PatchM (fun u => X u ∘ turn k b) := fun _ => m _
  rcases List.mem_append.mp hb with g|g
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp g
    exact (gradM t _ _).sub (gradM t _ _)
  split at g
  · obtain rfl := List.mem_singleton.mp g
    exact (columnsM ((t _).sub (t _)) ((t _).sub (t _))).sub
      (columnsM (((t _).sub (t _)).sub ((t _).sub (t _))) ((t _).sub (t _)))
  simp at g

lemma lengths_ex (m : PatchM X) (k : ℕ) (b : ℝ) :
    Event fun u => ∃ t ∈ lengths (X u) 0 k, b < Real.sqrt (2^k)*t := by
  have q : Event fun u => ∃ i : Fin (tests (2^k)).length,
      b < Real.sqrt (2^k)*frob (((tests (2^k)).get i) (X u)) := by
    exact Event.ex fun i => measurableSet_lt measurable_const
      (measurable_const.mul (frobM (testM m (List.get_mem _ i))))
  apply q.cong
  intro u
  simp only [lengths,zero_add,List.mem_map]
  constructor
  · rintro ⟨i,t⟩; exact ⟨_,⟨_,List.get_mem _ i,rfl⟩,t⟩
  rintro ⟨_,⟨f,hf,rfl⟩,g⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
  exact ⟨_,g⟩

lemma find_testM (m : PatchM X) (s : ℕ) (b : ℝ) :
    Disc fun u => (tests s).findIdx fun f => decide (b < Real.sqrt s * frob (f (X u))) := by
  suffices ∀ L : List (Patch → Plane × Plane), (∀ f ∈ L, f ∈ tests s) →
      Disc fun u => L.findIdx fun f => decide (b < Real.sqrt s*frob (f (X u))) from
    this _ (fun _ h => h)
  intro L
  induction L with
  | nil => intro; exact Disc.const _
  | cons f t ih =>
    intro h
    have a : Event fun u => b < Real.sqrt s * frob (f (X u)) :=
      measurableSet_lt measurable_const (measurable_const.mul (frobM (testM m (h f (.head _)))))
    exact disc_glue.split a (Disc.const 0) ((ih (fun _ e => h _ (.tail _ e))).map Nat.succ)
      (fun _ e => by simp [List.findIdx_cons,e]) (fun _ e => by simp [List.findIdx_cons,e])

lemma get_testM (m : PatchM X) (s : ℕ) (i : ℕ) :
    Measurable fun u => ((tests s)[i]?.getD 0) (X u) := by
  by_cases a : i < (tests s).length
  · simp only [List.getElem?_eq_getElem a,Option.getD_some]
    exact testM m (List.getElem_mem a)
  simp only [List.getElem?_eq_none (by omega : (tests s).length ≤ i),Option.getD_none]
  exact measurable_const

lemma directionM {F : Ω → Plane × Plane} (m : Measurable F) :
    Disc fun u =>
      let D := [(F u).1 0,(F u).1 1,(F u).2 0,(F u).2 1]
      let d := D.findIdx fun t => decide (frob (F u) ≤ 2*|t|)
      (d,decide (0 < D[d]?.getD 0)) := by
  let A := [fun u => (F u).1 0,fun u => (F u).1 1,fun u => (F u).2 0,fun u => (F u).2 1]
  have g (f) (h : f ∈ A) : Measurable f := by
    simp only [A,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> first | exact coord m.fst _ | exact coord m.snd _
  let k := fun (L : List (Ω → ℝ)) u => (L.map (· u)).findIdx fun t => decide (frob (F u) ≤ 2*|t|)
  have d (L) (h : ∀ f ∈ L, f ∈ A) : Disc (k L) := by
    induction L with
    | nil => exact Disc.const _
    | cons f l ih =>
      have e : Event fun u => frob (F u) ≤ 2*|f u| := measurableSet_le (frobM m)
        (measurable_const.mul (continuous_abs.measurable.comp (g f (h f (.head _)))))
      exact disc_glue.split e (Disc.const 0) ((ih fun _ t => h _ (.tail _ t)).map Nat.succ)
        (fun _ t => by simp [k,List.findIdx_cons,t]) (fun _ t => by simp [k,List.findIdx_cons,t])
  have a := d A fun _ t => t
  refine a.pair (disc_glue.bind (g := fun u i => decide (0 < (A.map (· u))[i]?.getD 0)) a ?_)
  intro i
  apply Event.decide
  refine measurableSet_lt measurable_const ?_
  by_cases e : i < A.length
  · simp only [List.getElem?_map,List.getElem?_eq_getElem e,Option.map_some,Option.getD_some]
    exact g _ (List.getElem_mem e)
  simp only [List.getElem?_map,List.getElem?_eq_none (le_of_not_gt e),Option.map_none,Option.getD_none]
  exact measurable_const

end Orient.Rec.Fibre
