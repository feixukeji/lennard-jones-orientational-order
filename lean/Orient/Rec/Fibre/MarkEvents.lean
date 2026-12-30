import Orient.Rec.Fibre.SectorEvents
import Order.ReadAtlas

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {r : Run} {j : ℕ} {p : Period}
  {X : Ω → Cloud} {x : Ω → Plane}

lemma roundM (d : ℝ) (m : Measurable x) : Disc fun u => Code.round d (x u) :=
  (Disc.of_meas ((coord m 0).div_const d).floor).pair (Disc.of_meas ((coord m 1).div_const d).floor)

namespace Sector
variable (h : Sector r j p X ι)
include h

lemma extraM (m : Measurable x) (k : ℕ) :
    Event fun u => extra r j p (X u) k (x u) := by
  have a := h.chart m (h.pos le_rfl) (2^k)
  refine Event.and (measurableSet_lt measurable_const
    (factorM (C := fun u => p.lift (points (X u))) h.sites (h.pos le_rfl) _ _ a)) ?_
  exact (Event.all fun i => (Event.const _).imp (h.good (a i))).and (lengths_ex a k r.a.b)

lemma selectionsM : Family TagM fun u => selections r j p (X u) := by
  let T (k) u := (X u).filter fun x => if k ≤ r.a.topBit j then k ∈ x.2 else
    100*2^k ≤ r.a.M j ∧ extra r j p (X u) k x.1
  have mt (k) : Family TagM (T k) := by
    unfold T
    apply h.fam.filter
    intro f mf
    by_cases e : k ≤ r.a.topBit j
    · simp only [ite_eq_left e]; exact mf.2.test (fun a => k ∈ a)
    simp only [ite_eq_right e]
    exact (Event.const _).and (h.extraM mf.1 k)
  let F (u : Ω) (k : ℕ) :=
    let idx := Record.cellIndex p (r.a.M j / 2^k)
    ((T k u).filter fun x => ∀ y ∈ T k u, idx x.1 = idx y.1 → key x.1 ≤ key y.1).image
      fun x => (x.1,k)
  have g (k) : Family TagM fun u => F u k := by
    unfold F
    dsimp only
    apply Family.img
    · apply (mt k).filter
      intro f mf
      apply (mt k).all
      intro g mg
      exact ((cell_idx p _ mf.1).eq (cell_idx p _ mg.1)).imp
        ((key_lt mg.1 mf.1).neg.cong fun _ => not_lt)
    exact fun _ m => ⟨m.1,Disc.const k⟩
  exact (Family.of_disc (Disc.const _)).join (F := F) fun _ d => Family.stable.bind d g

lemma failuresM : Family Measurable fun u => failures r j p (X u) := by
  unfold failures
  apply Family.img
  · exact h.fam.filter fun _ m => (h.good m.1).neg
  exact fun _ m => m.1

omit [Countable ι] in
lemma pointsM : Family Measurable fun u => (X u).image Prod.fst :=
  h.fam.img fun _ m => m.1

lemma fixedM : Family Measurable fun u => fixed r j p (X u) := by
  unfold fixed
  apply Family.merge
  · exact h.selectionsM.img fun _ m => m.1
  exact h.pointsM.filter fun _ mx => h.failuresM.ex fun _ my =>
    measurableSet_le (sepM p mx my) measurable_const

lemma stopM (Q : Cell) : Event fun u => stop r.a (r.a.M j) p (fixed r j p (X u)) Q :=
  (Event.const _).or (h.fixedM.all fun _ m => measurableSet_lt measurable_const
    ((gaugeM p).comp (((lift p _).comp m).sub measurable_const)))

lemma leavesM : Disc fun u => leaves r.a (r.a.M j) p (fixed r j p (X u)) := by
  unfold leaves
  apply Family.discrete
  apply (Family.of_disc (Disc.const _)).filter
  intro q mq
  exact event_glue.bind (g := fun u Q => stop r.a (r.a.M j) p (fixed r j p (X u)) Q ∧
    ∀ i < Q.1, ¬stop r.a (r.a.M j) p (fixed r j p (X u))
      (i,Q.2.1/2^(Q.1-i),Q.2.2/2^(Q.1-i))) mq fun Q =>
        (h.stopM _).and (Event.all fun i => (Event.const _).imp (h.stopM _).neg)

lemma localM (Q : Cell) : Sites fun u => localSet p Q (support p (X u)) :=
  local_sites (C := fun u => p.lift (points (X u))) h.sites _ _

lemma verticesM : Disc fun u => vertices r j p (X u) := by
  unfold vertices
  let P (u : Ω) (Q : Cell) := Code.threshold r.a ≤ side (r.a.M j) Q ∧
    (localSet p Q (support p (X u))).Nonempty
  refine ((Family.of_disc h.leavesM).filter (P := P) fun _ m =>
    event_glue.bind (g := P) m ?_).discrete
  intro Q
  exact (Event.const _).and ((h.localM Q).fam.nonempty.cong fun u => by simp)

lemma readM (Q : Cell) (n : ℕ) {y : Ω → Plane} (my : Measurable y) :
    Disc fun u => (readLeaf p (X u) n Q).2 (y u) :=
  ((h.localM Q).rankM (K := key) (fun _ _ => key_lt) my).map
    (fun k => tableAt (lookupLeaf n Q).2 k 0)

lemma labelsM (Q : Cell) (n : ℕ) :
    Disc fun u => labelsOf p Q (X u) (readLeaf p (X u) n Q).2 := by
  let D := h.localM Q
  let F := fun u x => (placeRank key (localSet p Q (support p (X u))) x,
    (readLeaf p (X u) n Q).2 x)
  have m : Disc fun u => ((D.fin u).toFinset).image (F u) :=
    (D.fam.img (F := F) fun _ my =>
      (D.rankM (K := key) (fun _ _ => key_lt) my).pair (h.readM Q n my)).discrete
  convert m using 1
  funext u
  apply Finset.coe_injective
  rw [label_graph,Finset.coe_image,Set.Finite.coe_toFinset]

lemma serialM (n : ℕ) : Disc fun u => serial r j p (X u) (readLeaf p (X u) n) := by
  let F := fun u Q => (Q,(lookupLeaf n Q).1,labelsOf p Q (X u) (readLeaf p (X u) n Q).2)
  have m : Disc fun u => (vertices r j p (X u)).image (F u) :=
    ((Family.of_disc h.verticesM).img (F := F) fun _ d =>
      disc_glue.bind (g := F) d fun Q => (Disc.const Q).pair
        ((Disc.const (lookupLeaf n Q).1).pair (h.labelsM Q n))).discrete
  exact m.map Encodable.encode

lemma overlapM (Q B : Cell) (n : ℕ) : Event fun u =>
    (Code.overlap p (support p (X u)) Q B).Nonempty ∧
    ∀ y ∈ Code.overlap p (support p (X u)) Q B,
      (readLeaf p (X u) n Q).2 y = (readLeaf p (X u) n B).2 (y+offset p Q B) := by
  let D := h.localM Q
  have e := D.ex (P := fun u y => y+offset p Q B ∈ localSet p B (support p (X u)))
    (fun _ m => (h.localM B).mem (m.add_const _))
  have v := D.all (P := fun u y => y+offset p Q B ∈ localSet p B (support p (X u)) →
    (readLeaf p (X u) n Q).2 y = (readLeaf p (X u) n B).2 (y+offset p Q B))
    (fun _ m => ((h.localM B).mem (m.add_const _)).imp
      ((h.readM Q n m).eq (h.readM B n (m.add_const _))))
  exact (e.and v).cong fun u => by simp only [Code.overlap,Set.Nonempty,mem_ofPred_eq,and_imp]

lemma fitsM (n : ℕ) : Event fun u => fits r j p (X u) (readLeaf p (X u) n) := by
  let P (u : Ω) (V : Finset Cell) := aligned V p (support p (X u)) (readLeaf p (X u) n) ∧
    ∀ Q ∈ V, predicts r j p Q (support p (X u)) (lookupLeaf n Q).1 (readLeaf p (X u) n Q).2 ∧
      (Q = root V p Q → ‖predict r.a (side (r.a.M j) Q) (lookupLeaf n Q).1 0‖ ≤
        2+10*prec r.a*side (r.a.M j) Q)
  refine event_glue.bind (g := P) h.verticesM fun V => Event.and ?_ ?_
  · exact Event.all fun Q => (Event.const _).imp ((Event.const _).imp
      (h.overlapM Q (parent V p Q) n))
  exact Event.all fun Q => (Event.const _).imp
    ((predictsM (h.localM Q) r j (Disc.const (lookupLeaf n Q).1)
      (v := fun u => (readLeaf p (X u) n Q).2) (fun _ m => h.readM Q n m)).and (Event.const _))

lemma chosenM : Disc fun u => chosenCode r j p (X u) := by
  have e (n) : Event fun u => admissibleCode r j p (X u) n :=
    ((h.fitsM n).and (h.serialM n n)).cong fun _ => (code_iff n).symm
  exact findM (g := some) (d := none) e
    (fun _ e => dite_eq_left e) (fun _ e => dite_eq_right e)

lemma entryM (Q : Cell) : Disc fun u =>
    readCode (chosenCode r j p (X u)) Q (decide (Q ∈ vertices r j p (X u))) :=
  (h.chosenM.pair ((h.verticesM.test (Q ∈ ·)).decide)).map fun t => readCode t.1 Q t.2

lemma predictionM (Q : Cell) : Disc fun u => prediction r j p Q (X u) := by
  convert (h.entryM Q).map Prod.fst using 1
  funext u
  exact (chosen_spec r j p (X u) Q).1

lemma atlasM (Q : Cell) {f : Ω → Plane} (m : Measurable f) :
    Disc fun u => if f u ∈ localSet p Q (support p (X u)) then
      Code.atlas r j p Q (X u) (f u) else 0 := by
  have d := (h.entryM Q).pair ((h.localM Q).rankM (K := key) (fun _ _ => key_lt) m)
  refine disc_glue.split ((h.localM Q).mem m)
    (d.map fun a => tableAt a.1.2 a.2 0) (Disc.const 0) ?_ (fun _ e => ite_eq_right e)
  intro u e
  rw [ite_eq_left e]
  exact (chosen_spec r j p (X u) Q).2 _ e

lemma candidatesM (Q : Cell) : Family EntryM fun u => candidates r j p (X u) Q := by
  let A := fun u => ((X u).image Prod.fst).image (liftAt p (ctr p Q))
  have ma : Family Measurable A := h.pointsM.img (fun _ m => (lift _ _).comp m)
  let S := fun u => support p (X u)
  let T := fun u => localSet p Q (S u)
  let d := fun u => prediction r j p Q (X u)
  let v := fun u x => if x ∈ T u then Code.atlas r j p Q (X u) x else (0:Lattice)
  have mv (f) (m : Measurable f) : Disc (fun u => v u (f u)) := h.atlasM Q m
  let a := side (r.a.M j) Q
  let P := fun (d : Lattice × ℤ) (i : Lattice) =>
    Code.gauge p ((rotP (d.2*prec r.a)).symm (triPoint 1 i-predict r.a a d 0)) ≤ 0.5625*a
  by_cases e : a < Code.threshold r.a
  · unfold candidates
    dsimp only
    simp only [ite_eq_left (show side (r.a.M j) Q < Code.threshold r.a from e)]
    apply Family.img
    · exact ma.filter fun _ m => cell_idx p _ ((wrap p).comp m) _
    exact fun _ m => ⟨roundM _ (m.sub measurable_const),m⟩
  let F := fun u => ((A u).filter fun x => x ∈ T u ∧ P (d u) (v u x)).image (fun x => (v u x,x))
  have g : Family EntryM F := by
    unfold F
    apply Family.img
    · exact ma.filter fun f m => ((h.localM Q).mem m).and
        (((h.predictionM Q).pair (mv f m)).test fun z => P z.1 z.2)
    exact fun f m => ⟨mv f m,m⟩
  have eq (u) : candidates r j p (X u) Q = F u := by
    unfold candidates
    dsimp only
    rw [ite_eq_right (show ¬side (r.a.M j) Q < Code.threshold r.a from e)]
    change ((A u).filter fun x => x ∈ T u ∧ P (d u) (Code.atlas r j p Q (X u) x)).image _ = _
    ext z
    simp only [F,Finset.mem_image,Finset.mem_filter]
    apply exists_congr
    intro x
    by_cases m : x ∈ T u <;> simp [v,m]
  simp_rw [eq]
  exact g

lemma entriesM : Family EntryM fun u => entries r j p (X u) := by
  let F := fun u Q => (candidates r j p (X u) Q).image fun i => (Encodable.encode (Q,i.1),i.2)
  refine (Family.of_disc h.leavesM).join (F := F) fun _ m =>
    Family.stable.bind (g := F) m ?_
  intro Q
  exact (h.candidatesM Q).img (fun _ a => ⟨a.1.map fun v => Encodable.encode (Q,v),a.2⟩)

lemma occupiedM : Disc fun u => occupied r j p (X u) := by
  let P := fun u Q => Code.threshold r.a ≤ side (r.a.M j) Q ∧ (candidates r j p (X u) Q).Nonempty
  exact ((Family.of_disc h.leavesM).filter (P := P) fun _ m => event_glue.bind
    (g := P) m fun Q => (Event.const _).and (h.candidatesM Q).nonempty).discrete

lemma firstM (m : Measurable x) : Disc fun u => first p (entries r j p (X u)) (x u) := by
  let V := fun u => (entries r j p (X u)).filter fun i => p.wrap i.2 = x u
  have a : Family EntryM V := h.entriesM.filter fun _ f => eqM _ _ ((wrap p).comp f.2) m
  have b : Disc fun u => (V u).image Prod.fst := (a.img fun _ f => f.1).discrete
  let g := fun t : Finset ℕ => if h : t.Nonempty then t.min' h else 0
  convert b.map g using 1
  funext u
  unfold first g
  dsimp only
  by_cases e : (V u).Nonempty
  · change (if h : (V u).Nonempty then _ else _) = _
    rw [dite_eq_left e,dite_eq_left (e.image _)]
  simp [V] at e
  simp [V]

end Sector
end Orient.Rec.Fibre
