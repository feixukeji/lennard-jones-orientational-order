import Orient.Design.Leaves

/-! §4.2. Each component of the occupied regular leaves has a single
root. On a forest edge the two charts use the same lattice coordinates
in the adjacent lifts. Only roots have an independent choice of origin. -/
noncomputable section
open LJ LJ.Local Set Relation
open scoped Classical
namespace Orient.Concrete.Code

def centreIndex (x : Plane) : Lattice :=
  (⌊x 0-x 1/Real.sqrt 3⌋, ⌊2*x 1/Real.sqrt 3⌋)

def vertices (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (leaves r.a (r.a.M j) p (fixed r j p X)).filter fun Q =>
    threshold r.a ≤ side (r.a.M j) Q ∧ (localSet p Q (support p X)).Nonempty

/-- The open subedge condition excludes contacts at a single corner. -/
def touching (p : Period) (Q B : Cell) : Prop :=
  let y := (rotP p.angle).symm (liftAt p (ctr p Q) (ctr p B) - ctr p Q)
  let d := (p.L/2^Q.1 + p.L/2^B.1)/2
  let a := |y 0-y 1/Real.sqrt 3|
  let b := |2*y 1/Real.sqrt 3|
  (a = d ∧ b < d) ∨ (b = d ∧ a < d)

def edge (V : Finset Cell) (p : Period) (Q B : Cell) :=
  Q ∈ V ∧ B ∈ V ∧ Q ≠ B ∧ (touching p Q B ∨ touching p B Q)

def component (V : Finset Cell) (p : Period) (Q : Cell) :=
  V.filter fun B => ReflTransGen (edge V p) Q B

def pick (V : Finset Cell) (Q : Cell) : Cell :=
  if h : V.Nonempty then (V.exists_min_image Encodable.encode h).choose else Q

lemma pick_mem {V : Finset Cell} (h : V.Nonempty) (Q : Cell) : pick V Q ∈ V := by
  rw [pick,dite_eq_left h]
  exact (V.exists_min_image Encodable.encode h).choose_spec.1

def root (V : Finset Cell) (p : Period) (Q : Cell) :=
  let C := component V p Q
  pick (C.filter fun B => B.1 = C.sup Prod.fst) (0,0,0)

def walk (V : Finset Cell) (p : Period) (T : Cell) : ℕ → Cell → Prop
  | 0,Q => Q = T
  | n+1,Q => ∃ B, edge V p Q B ∧ walk V p T n B

def depth (V : Finset Cell) (p : Period) (Q : Cell) :=
  if h : ∃ n, walk V p (root V p Q) n Q then Nat.find h else 0

def parents (V : Finset Cell) (p : Period) (Q : Cell) :=
  V.filter fun B => edge V p Q B ∧ depth V p B + 1 = depth V p Q

def parent (V : Finset Cell) (p : Period) (Q : Cell) := pick (parents V p Q) Q

variable {V : Finset Cell} {p : Period} {Q B : Cell}

lemma root_spec (hQ : Q ∈ V) :
    root V p Q ∈ component V p Q ∧
      (root V p Q).1 = (component V p Q).sup Prod.fst := by
  let C := component V p Q
  have h : C.Nonempty := ⟨Q,Finset.mem_filter.mpr ⟨hQ,.refl⟩⟩
  obtain ⟨B,hB,e⟩ := Finset.exists_mem_eq_sup C h Prod.fst
  exact Finset.mem_filter.mp (pick_mem
    (V := C.filter fun a => a.1 = C.sup Prod.fst) ⟨B,Finset.mem_filter.mpr ⟨hB,e.symm⟩⟩ _)

lemma root_adjacent (h : edge V p Q B) : root V p Q = root V p B := by
  have k : edge V p B Q := ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩
  have e : component V p Q = component V p B := by
    ext x
    simp only [component,Finset.mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun a => (ReflTransGen.single k).trans a,fun a => (ReflTransGen.single h).trans a⟩
  unfold root
  rw [e]

lemma walk_exists (hQ : Q ∈ V) : ∃ n, walk V p (root V p Q) n Q := by
  have e := (Finset.mem_filter.mp (root_spec (p := p) hQ).1).2
  suffices ∀ A T, ReflTransGen (edge V p) A T → ∃ n, walk V p T n A from this _ _ e
  intro A T path
  induction path using ReflTransGen.head_induction_on with
  | refl => exact ⟨0,rfl⟩
  | head h _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,_,h,hn⟩

lemma shortest (hQ : Q ∈ V) :
    walk V p (root V p Q) (depth V p Q) Q ∧
    ∀ n, walk V p (root V p Q) n Q → depth V p Q ≤ n := by
  have h := walk_exists (p := p) hQ
  rw [depth,dite_eq_left h]
  exact ⟨Nat.find_spec h,fun _ => Nat.find_min' h⟩

lemma parent_step (hQ : Q ∈ V) (hn : Q ≠ root V p Q) :
    edge V p Q (parent V p Q) ∧ depth V p (parent V p Q) + 1 = depth V p Q := by
  obtain ⟨path,least⟩ := shortest (p := p) hQ
  have ne : (parents V p Q).Nonempty := by
    cases e : depth V p Q with
    | zero => rw [e] at path; exact (hn path).elim
    | succ n =>
      rw [e,walk] at path
      obtain ⟨A,hA,a⟩ := path
      obtain ⟨b,m⟩ := shortest (p := p) hA.2.1
      rw [← root_adjacent hA] at b m
      have i := m n a
      have j := least (depth V p A+1) ⟨A,hA,b⟩
      exact ⟨A,Finset.mem_filter.mpr ⟨hA.2.1,hA,by omega⟩⟩
  exact (Finset.mem_filter.mp (pick_mem ne Q)).2

/-- A common relabelling cannot slide only some of the charts along the
tree. This does not require a bound on the size of a component. -/
theorem fixed_translations {v : Cell → Lattice}
    (anchor : ∀ Q ∈ V, Q = root V p Q → v Q = 0)
    (step : ∀ Q ∈ V, Q ≠ root V p Q → v Q = v (parent V p Q)) :
    ∀ Q ∈ V, v Q = 0 := by
  suffices ∀ n, ∀ Q ∈ V, depth V p Q = n → v Q = 0 from fun Q hQ => this _ Q hQ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hQ d
    by_cases a : Q = root V p Q
    · exact anchor Q hQ a
    obtain ⟨he,hd⟩ := parent_step hQ a
    exact (step Q hQ a).trans (ih _ (by omega : depth V p (parent V p Q) < n)
      _ he.2.1 rfl)

def offset (p : Period) (Q B : Cell) := liftAt p (ctr p B) (ctr p Q) - ctr p Q

def overlap (p : Period) (S : Set Plane) (Q B : Cell) :=
  {x ∈ localSet p Q S | x + offset p Q B ∈ localSet p B S}

abbrev Chart := (Lattice × ℤ) × (Plane → Lattice)
def aligned (V : Finset Cell) (p : Period) (S : Set Plane) (f : Cell → Chart) :=
  ∀ Q ∈ V, Q ≠ root V p Q →
    let B := parent V p Q
    (overlap p S Q B).Nonempty ∧
      ∀ x ∈ overlap p S Q B, (f Q).2 x = (f B).2 (x + offset p Q B)

theorem no_independent_origins {S : Set Plane} {f g : Cell → Chart} {v : Cell → Lattice}
    (hf : aligned V p S f) (hg : aligned V p S g)
    (roots : ∀ Q ∈ V, Q = root V p Q → v Q = 0)
    (trans : ∀ Q ∈ V, ∀ x ∈ localSet p Q S, (g Q).2 x = (f Q).2 x + v Q) :
    ∀ Q ∈ V, v Q = 0 := by
  apply fixed_translations roots
  intro Q hQ hn
  have hB := (parent_step hQ hn).1.2.1
  obtain ⟨x,hx⟩ := (hf Q hQ hn).1
  have e := (hg Q hQ hn).2 x hx
  rw [trans Q hQ x hx.1,trans _ hB _ hx.2,(hf Q hQ hn).2 x hx] at e
  exact add_left_cancel e

def predicts (r : Run) (j : ℕ) (p : Period) (Q : Cell) (S : Set Plane)
    (d : Lattice × ℤ) (v : Plane → Lattice) :=
  let D := localSet p Q S
  let u := side (r.a.M j) Q
  let l := r.spacing j
  let P := predict r.a u d
  InjOn v D ∧ |(d.2:ℝ)*prec r.a| ≤ 7 ∧
    (∀ x ∈ D, ‖triPoint 1 (v x) - P (l⁻¹ • (x-ctr p Q))‖ ≤ 10*prec r.a*u) ∧
    (∀ x ∈ D, ∀ y ∈ D, near l x y ↔ hex (v y - v x) = 1) ∧
    (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, near l x y → near l x z → near l y z →
      0 < Local.cross (y-x) (z-x) →
      0 < Local.cross (triPoint 1 (v y-v x)) (triPoint 1 (v z-v x)))

def fits (r : Run) (j : ℕ) (p : Period) (X : Cloud) (f : Cell → Chart) :=
  let V := vertices r j p X
  aligned V p (support p X) f ∧ ∀ Q ∈ V,
    predicts r j p Q (support p X) (f Q).1 (f Q).2 ∧
    (Q = root V p Q → let u := side (r.a.M j) Q
      ‖predict r.a u (f Q).1 0‖ ≤ 2 + 10 * prec r.a * u)

def labelsOf (p : Period) (Q : Cell) (X : Cloud) (v : Plane → Lattice) :
    Finset (ℕ × Lattice) :=
  let D := localSet p Q (support p X)
  let R := ‖ctr p Q‖ + 6*p.L
  (((p.lift (points X)).trace R).filter (· ∈ D)).image
    fun x => ({y ∈ D | key y < key x}.ncard,v x)

def serial (r : Run) (j : ℕ) (p : Period) (X : Cloud) (f : Cell → Chart) :=
  Encodable.encode ((vertices r j p X).image fun Q => (Q,(f Q).1,labelsOf p Q X (f Q).2))

/-- Minimize the code of the entire compatible chart system at once.
Use a total default when no such system exists. -/
def rawCharts (r : Run) (j : ℕ) (p : Period) (X : Cloud) : Cell → Chart :=
  let P := fun n => ∃ f, fits r j p X f ∧ serial r j p X f = n
  if h : ∃ n, P n then (Nat.find_spec h).choose else fun _ => ((0,0),0)

def charts (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q : Cell) : Chart :=
  if Q ∈ vertices r j p X then rawCharts r j p X Q else ((0,0),0)

lemma charts_fit {r : Run} {j : ℕ} {X : Cloud} (h : ∃ f, fits r j p X f) :
    fits r j p X (charts r j p X) := by
  obtain ⟨f,hf⟩ := h
  have e : ∃ n, ∃ g, fits r j p X g ∧ serial r j p X g = n := ⟨_,f,hf,rfl⟩
  have f : fits r j p X (rawCharts r j p X) := by
    dsimp only [rawCharts]
    rw [dite_eq_left e]
    exact (Nat.find_spec e).choose_spec.1
  refine ⟨?_,?_⟩
  · intro Q hQ hn
    dsimp only [charts]
    rw [ite_eq_left hQ,ite_eq_left (parent_step hQ hn).1.2.1]
    exact f.1 Q hQ hn
  intro Q hQ
  rw [charts,ite_eq_left hQ]
  exact f.2 _ hQ

def prediction (r : Run) (j : ℕ) (p : Period) (Q : Cell) (X : Cloud) :=
  (charts r j p X Q).1
def atlas (r : Run) (j : ℕ) (p : Period) (Q : Cell) (X : Cloud) :=
  (charts r j p X Q).2

end Orient.Concrete.Code
