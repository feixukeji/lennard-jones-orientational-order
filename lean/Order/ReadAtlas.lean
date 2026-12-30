import Orient.Rec.Fibre.AtlasEvents

/-! A natural number encodes the predictions and the entire graph of
labels in each active leaf. A site is addressed by its lexicographic
rank in that leaf. This permits a countable search for a compatible
atlas, although a chart itself is a function on the plane. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

abbrev LeafEntry := (Lattice × ℤ) × Finset (ℕ × Lattice)
abbrev LeafTable := Finset (Cell × LeafEntry)

def lookupLeaf (n : ℕ) (Q : Cell) : LeafEntry :=
  let A := (Encodable.decode n : Option LeafTable).getD ∅
  if h : ∃ a, (Q,a) ∈ A then h.choose else (0,∅)

def readLeaf (p : Period) (X : Cloud) (n : ℕ) (Q : Cell) : Chart :=
  let t := lookupLeaf n Q
  let D := localSet p Q (support p X)
  (t.1,fun x => tableAt t.2 (placeRank key D x) 0)

def agrees (r : Run) (j : ℕ) (p : Period) (X : Cloud) (f g : Cell → Chart) :=
  ∀ Q ∈ vertices r j p X, (f Q).1 = (g Q).1 ∧
    EqOn (f Q).2 (g Q).2 (localSet p Q (support p X))

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell} {f g : Cell → Chart}

lemma label_graph (p : Period) (Q : Cell) (X : Cloud) (v : Plane → Lattice) :
    let D := localSet p Q (support p X)
    (labelsOf p Q X v : Set (ℕ × Lattice)) = (fun x => (placeRank key D x,v x)) '' D := by
  intro D
  unfold labelsOf
  dsimp only
  rw [Finset.coe_image]
  apply congrArg (Set.image (fun x => (placeRank key D x,v x)))
  ext x
  rw [Finset.mem_coe,Finset.mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  rw [Config.mem_trace]
  have b : p.L/2^Q.1 ≤ p.L := div_le_self p.pos.le (one_le_pow₀ (by norm_num))
  have a := h.2
  rw [mul_div_assoc] at a
  refine ⟨h.1,?_⟩
  have t := norm_add_le (x-ctr p Q) (ctr p Q)
  rw [sub_add_cancel] at t
  linarith [norm_gauge p (x-ctr p Q)]

lemma read_agrees (r : Run) (j : ℕ) (p : Period) (X : Cloud) (f : Cell → Chart) :
    agrees r j p X f (readLeaf p X (serial r j p X f)) := by
  intro Q hQ
  let F := fun B => (B,(f B).1,labelsOf p B X (f B).2)
  let A := (vertices r j p X).image F
  have t : ∃ a, (Q,a) ∈ A := ⟨_,Finset.mem_image_of_mem F hQ⟩
  have l : lookupLeaf (serial r j p X f) Q = ((f Q).1,labelsOf p Q X (f Q).2) := by
    rw [lookupLeaf,serial,Encodable.encodek]
    dsimp only [Option.getD]
    rw [dite_eq_left t]
    obtain ⟨B,_,e⟩ := Finset.mem_image.mp t.choose_spec
    have b : B = Q := congrArg Prod.fst e
    subst B
    exact (congrArg Prod.snd e).symm
  simp only [readLeaf,l]
  have finite := finite_local p Q (p.lift (points X))
  exact ⟨trivial,(table_graph (rank_inj key_injective finite) (label_graph p Q X (f Q).2) 0).symm⟩

lemma agrees.serial_eq (h : agrees r j p X f g) :
    serial r j p X f = serial r j p X g := by
  apply congrArg Encodable.encode
  apply Finset.image_congr
  intro Q hQ
  obtain ⟨hd,hv⟩ := h Q hQ
  refine Prod.ext rfl (Prod.ext hd (Finset.coe_injective ?_))
  rw [label_graph,label_graph]
  exact Set.image_congr fun _ m => Prod.ext rfl (hv m)

lemma agrees.valid (h : agrees r j p X f g) (hf : fits r j p X f) : fits r j p X g := by
  refine ⟨?_,?_⟩
  · intro Q hQ hn
    have b := (parent_step hQ hn).1.2.1
    obtain ⟨ne,e⟩ := hf.1 Q hQ hn
    refine ⟨ne,fun x hx => ?_⟩
    exact ((h _ hQ).2 hx.1).symm.trans ((e x hx).trans ((h _ b).2 hx.2))
  intro Q hQ
  obtain ⟨e,k⟩ := h Q hQ
  obtain ⟨a,b⟩ := hf.2 Q hQ
  rw [← e]
  exact ⟨pred_cong k a,b⟩

def admissibleCode (r : Run) (j : ℕ) (p : Period) (X : Cloud) (n : ℕ) :=
  ∃ f, fits r j p X f ∧ serial r j p X f = n

lemma code_iff (n : ℕ) : admissibleCode r j p X n ↔
    fits r j p X (readLeaf p X n) ∧ serial r j p X (readLeaf p X n) = n := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨f,hf,rfl⟩
  have e := read_agrees r j p X f
  exact ⟨e.valid hf,e.serial_eq.symm⟩

def chosenCode (r : Run) (j : ℕ) (p : Period) (X : Cloud) : Option ℕ :=
  if h : ∃ n, admissibleCode r j p X n then some (Nat.find h) else none

def readCode (n : Option ℕ) (Q : Cell) (active : Bool) : LeafEntry :=
  if active then (n.map fun i => lookupLeaf i Q).getD (0,∅) else (0,∅)

lemma chosen_spec (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell) :
    let T := readCode (chosenCode r j p X) Q (decide (Q ∈ vertices r j p X))
    let D := localSet p Q (support p X)
    prediction r j p Q X = T.1 ∧
      ∀ x ∈ D, Code.atlas r j p Q X x = tableAt T.2 (placeRank key D x) 0 := by
  intro T D
  by_cases hQ : Q ∈ vertices r j p X
  · by_cases h : ∃ n, admissibleCode r j p X n
    · have e := Nat.find_spec h
      have he := read_agrees r j p X e.choose Q hQ
      rw [e.choose_spec.2] at he
      have eq : rawCharts r j p X = e.choose := dite_eq_left h
      simp only [T,chosenCode,dite_eq_left h,readCode,hQ,decide_true,ite_true,Option.map_some,
        Option.getD,prediction,Code.atlas,charts,eq]
      exact ⟨he.1,fun _ m => he.2 m⟩
    have eq : rawCharts r j p X = fun _ => ((0,0),0) := dite_eq_right h
    simp [T,chosenCode,h,readCode,hQ,prediction,Code.atlas,charts,eq,tableAt]
  simp [T,hQ,readCode,prediction,Code.atlas,charts,tableAt]

end Orient.Rec.Fibre
